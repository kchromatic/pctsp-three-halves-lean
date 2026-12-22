module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeSubtourLPV11
public import PCTSP.TransferV6

@[expose] public section

/-! The ordinary tour algorithm need only round a precomputed optimal
subtour vector. All matrix extraction, exact LP optimization, reindexing,
and polynomial runtime composition are internal to Lean. -/
namespace PCTSP.RuntimeSubtour
open Finset Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow RuntimeMetricOutput
open TransferV6 (restrictQ subtour_restrict length_restrict)
set_option maxHeartbeats 1500000

abbrev GivenInput := MatrixTape × List ℚ
abbrev givenInputEnc := encProd matrixEnc (encList encRat)
abbrev Rounder := GivenInput → Cities

/-- Only the rounding stage of a strict ordinary metric TSP algorithm
remains external. The matrix is indexed by positions, starting at zero;
the supplied subtour vector is guaranteed feasible and exactly optimal. -/
def GivenOptimalCorrect (ε : ℚ) (rounder : Rounder) : Prop :=
  ∀ (n : ℕ) (d : Fin n → Fin n → ℚ) (r : Fin n) (q : Fin n × Fin n → ℚ),
    r.val = 0 → 2 < n → Split.Metric d →
    (∀ a b, a ≠ b → 0 < d a b) → Split.Subtour univ q →
    (∀ z, Split.Subtour univ z → Split.length d q ≤ Split.length d z) →
    ∃ bs : List (Fin n), rounder (packMatrix d,(enumE n).map q) = bs.map Fin.val ∧
      lastCity r bs = r ∧ (∀ a, a ∈ r::bs) ∧
      metricTravel d r bs ≤ (3/2-ε)*Split.length d q

def withLP (rounder : Rounder) (t : MetricTape) : Cities :=
  let q := solve t.2
  (rounder (t.2,q.2)).map (fun i => t.1.getD i 0)

theorem withLP_time {rounder : Rounder} (h : ComputableInPolyTime rounder givenInputEnc cityEnc) :
    ComputableInPolyTime (withLP rounder) metricTapeEnc cityEnc := by
  let t := id' (encIn := metricTapeEnc)
  have f := h.comp (t.snd'.prod (solve_time.comp t.snd').snd')
  let u := id' (encIn := encProd metricTapeEnc encUnary)
  exact mapWithInput f (listGetDWithInput u.fst'.fst' u.snd' 0)

section Equiv
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem cap_equiv (e : A ≃ B) (q : B × B → ℚ) (S : Finset A) :
    Split.cap (fun ab => q (e ab.1,e ab.2)) S = Split.cap q (S.map e.toEmbedding) := by
  unfold Split.cap
  apply Fintype.sum_equiv (e.prodCongr e)
  rintro ⟨a,b⟩
  simp [Split.sep,Finset.mem_map_equiv]

theorem length_equiv (e : A ≃ B) (d : B → B → ℚ) (q : B × B → ℚ) :
    Split.length (fun a b => d (e a) (e b)) (fun ab => q (e ab.1,e ab.2)) =
      Split.length d q := by
  unfold Split.length
  apply Fintype.sum_equiv (e.prodCongr e)
  intro x
  rfl

theorem subtour_equiv (e : A ≃ B) (q : B × B → ℚ) (h : Split.Subtour univ q) :
    Split.Subtour univ (fun ab => q (e ab.1,e ab.2)) := by
  refine ⟨⟨fun ab => h.nn (e ab.1,e ab.2),?_⟩,?_,?_⟩
  · intro S hs
    rw [cap_equiv]
    apply h.cuts
    obtain ⟨⟨a,_,ha⟩,⟨b,_,hb⟩⟩ := hs
    exact ⟨⟨e a,mem_univ _,by simpa [Finset.mem_map_equiv] using ha⟩,
      ⟨e b,mem_univ _,by simpa [Finset.mem_map_equiv] using hb⟩⟩
  · intro a b hp
    exact ⟨mem_univ _,mem_univ _,fun he => (h.supp (e a) (e b) hp).2.2 (congrArg e he)⟩
  · intro a _
    rw [cap_equiv,Finset.map_singleton]
    exact h.degree (e a) (mem_univ _)

theorem lastCity_map (f : A → B) (a : A) (bs : List A) :
    lastCity (f a) (bs.map f) = f (lastCity a bs) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => exact ih b

theorem metricTravel_map (f : A → B) (d : B → B → ℚ) (a : A) (bs : List A) :
    metricTravel d (f a) (bs.map f) = metricTravel (fun x y => d (f x) (f y)) a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simpa [metricTravel] using congrArg (d (f a) (f b) + ·) (ih b)
end Equiv

section Reindex
variable {N : ℕ} (as : List (Fin N))
noncomputable def positionalEquiv (h : as.Nodup) : Fin as.length ≃ ↥as.toFinset :=
  Equiv.ofBijective (fun i => ⟨as.get i,by simpa using List.get_mem as i⟩) (by
    constructor
    · intro a b hab
      exact h.injective_get (congrArg Subtype.val hab)
    · intro a
      have ha : a.val ∈ as.toFinset := a.property
      obtain ⟨i,hi⟩ := List.get_of_mem (List.mem_toFinset.mp ha)
      exact ⟨i,Subtype.ext hi⟩)

theorem positionalEquiv_apply (h : as.Nodup) (i : Fin as.length) :
    (positionalEquiv as h i).val = as.get i := rfl

theorem pullback_subtour (h : as.Nodup) (q : Fin N × Fin N → ℚ)
    (hq : Split.Subtour as.toFinset q) :
    Split.Subtour univ (fun ab => q (as.get ab.1,as.get ab.2)) :=
  subtour_equiv (positionalEquiv as h) (restrictQ as.toFinset q) (subtour_restrict hq)

theorem pullback_length (h : as.Nodup) (d : Fin N → Fin N → ℚ) (q : Fin N × Fin N → ℚ)
    (hq : Split.Subtour as.toFinset q) :
    Split.length (fun a b => d (as.get a) (as.get b)) (fun ab => q (as.get ab.1,as.get ab.2)) =
      Split.length d q := by
  calc
    _ = Split.length (fun a b : ↥as.toFinset => d a.val b.val) (restrictQ as.toFinset q) :=
      length_equiv (positionalEquiv as h) _ _
    _ = _ := length_restrict hq d

theorem enum_get : (enum as.length).map as.get = as := by
  rw [enum,← List.ofFn_eq_map,List.ofFn_get]

theorem packMatrix_positional (d : Fin N → Fin N → ℚ) :
    packMatrix (fun a b => d (as.get a) (as.get b)) = (packMetric as d).2 := by
  unfold packMatrix packMetric
  simp only
  have h : (fun a : Fin as.length => List.map (fun b => d (as.get a) (as.get b)) (enum as.length)) =
      fun a => as.map (d (as.get a)) := by
    funext a
    change List.map (d (as.get a) ∘ as.get) (enum as.length) = _
    rw [← List.map_map,enum_get as]
  rw [h]
  change List.map ((fun a => as.map (d a)) ∘ as.get) (enum as.length) = _
  rw [← List.map_map,enum_get as]

theorem getD_label (i : Fin as.length) :
    (as.map Fin.val).getD i.val 0 = (as.get i).val := by
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt),List.getElem_map]
  rfl

theorem head_get (r : Fin N) (hr : as.head? = some r) (i : Fin as.length) (hi : i.val = 0) :
    as.get i = r := by
  rw [List.head?_eq_getElem?,← hi,List.getElem?_eq_getElem i.isLt] at hr
  exact Option.some.inj hr

end Reindex

theorem withLP_correct {rounder : Rounder} {ε : ℚ}
    (hround : GivenOptimalCorrect ε rounder) (he : ε ≤ 3/2) :
    OrdinaryCorrect ε (withLP rounder) := by
  intro N as r d hnod hr hn hm hpos
  let R : Fin as.length := ⟨0,by omega⟩
  let D : Fin as.length → Fin as.length → ℚ := fun a b => d (as.get a) (as.get b)
  have hmD : Split.Metric D := ⟨fun a b => hm.nonneg _ _,fun a => hm.self _,
    fun a b => hm.symm _ _,fun a b c => hm.tri _ _ _⟩
  have hpD : ∀ a b, a ≠ b → 0 < D a b := fun a b hh =>
    hpos _ (List.get_mem as a) _ (List.get_mem as b) (fun hab => hh (hnod.injective_get hab))
  have hR : as.get R = r := head_get as r hr R rfl
  obtain ⟨q,hq,hf,hmin⟩ := solve_spec D hmD (by omega)
  obtain ⟨bs,hbs,hclose,hvisit,hcost⟩ :=
    hround as.length D R q rfl hn hmD hpD hf hmin
  refine ⟨bs.map as.get,?_,?_,?_,?_,?_⟩
  · unfold withLP
    rw [← packMatrix_positional as d,hq]
    change (rounder (packMatrix D,(enumE as.length).map q)).map _ = _
    rw [hbs]
    simp only [packMetric,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro i hi
    exact getD_label as i
  · rw [← hR,lastCity_map,hclose]
  · intro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact List.get_mem as i
  · intro a ha
    obtain ⟨i,hi⟩ := List.get_of_mem ha
    rcases List.mem_cons.mp (hvisit i) with h | h
    · exact List.mem_cons.mpr (.inl (hi.symm.trans ((congrArg as.get h).trans hR)))
    · exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨i,h,hi⟩))
  · intro z hz
    rw [← hR,metricTravel_map]
    refine le_trans hcost ?_
    have hl := hmin _ (pullback_subtour as hnod z hz)
    rw [pullback_length as hnod d z hz] at hl
    exact mul_le_mul_of_nonneg_left hl (by linarith)

#print axioms withLP_time
#print axioms withLP_correct
end PCTSP.RuntimeSubtour
