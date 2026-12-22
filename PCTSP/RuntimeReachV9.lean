module

public import PCTSP.RuntimeOddCutSpecV8
public import PCTSP.ExecutableSupplementV7

@[expose] public section

/-! Mask-only breadth-first reachability. Unlike the typed route table,
the raw tape keeps only the reached-bit of each vertex. The graph and
eligibility mask are read-only, and each round has fixed encoded width.
The exact relation to the typed route-table algorithm is proved below. -/
namespace PCTSP.RuntimeRestore
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut

abbrev ReachParams := Net × Mask
abbrev reachParamsEnc := encProd netEnc maskEnc
abbrev ReachInput := ReachParams × Mask
abbrev reachInputEnc := encProd reachParamsEnc maskEnc

def touchAt (g : Net) (a : Mask) (v e : ℕ) : Bool :=
  let ab := (record g e).1
  (decide (ab.1 = v) && a.getD ab.2 false) ||
  (decide (ab.2 = v) && a.getD ab.1 false)

def stepAt (g : Net) (F a : Mask) (v : ℕ) : Bool :=
  a.getD v false || (List.range g.2.length).any fun e =>
    F.getD e false && touchAt g a v e

def expand (p : ReachParams) (a : Mask) : Mask :=
  (List.range p.1.1).map (stepAt p.1 p.2 a)

def reach (g : Net) (F R : Mask) : Mask := (expand (g,F))^[g.1] (fit g.1 R)

theorem touchAt_time {γ : Type} {src : γ ↪ List Bool} {g : γ → Net} {a : γ → Mask}
    {v e : γ → ℕ} (hg : ComputableInPolyTime g src netEnc)
    (ha : ComputableInPolyTime a src maskEnc) (hv : ComputableInPolyTime v src encUnary)
    (he : ComputableInPolyTime e src encUnary) :
    ComputableInPolyTime (fun z => touchAt (g z) (a z) (v z) (e z)) src encBool := by
  have ab := (record_time.comp (hg.prod he)).fst'
  have p := bool_and.comp ((ab.fst'.decide_eq' hv).prod (listGetDWithInput ha ab.snd' false))
  have q := bool_and.comp ((ab.snd'.decide_eq' hv).prod (listGetDWithInput ha ab.fst' false))
  exact bool_or.comp (p.prod q)

theorem stepAt_time {γ : Type} {src : γ ↪ List Bool} {g : γ → Net} {F a : γ → Mask}
    {v : γ → ℕ} (hg : ComputableInPolyTime g src netEnc)
    (hF : ComputableInPolyTime F src maskEnc) (ha : ComputableInPolyTime a src maskEnc)
    (hv : ComputableInPolyTime v src encUnary) :
    ComputableInPolyTime (fun z => stepAt (g z) (F z) (a z) (v z)) src encBool := by
  have p := fst src encUnary
  have i := snd src encUnary
  have yes := listGetDWithInput (hF.comp p) i false
  have touch := touchAt_time (hg.comp p) (ha.comp p) (hv.comp p) i
  have more := anyWithInput (test := fun z i => (F z).getD i false && touchAt (g z) (a z) (v z) i)
    (range.comp ((length_list edgeEnc).comp hg.snd')) (bool_and.comp (yes.prod touch))
  exact bool_or.comp ((listGetDWithInput ha hv false).prod more)

theorem expand_time : ComputableInPolyTime (fun q : ReachInput => expand q.1 q.2)
    reachInputEnc maskEnc := by
  have p := fst reachInputEnc encUnary
  have i := snd reachInputEnc encUnary
  exact listTabulate (g := fun z i => stepAt z.1.1 z.1.2 z.2 i)
    (id' (encIn := reachInputEnc)).fst'.fst'.fst' (stepAt_time p.fst'.fst' p.fst'.snd' p.snd' i)

theorem expand_length (p : ReachParams) (a : Mask) : (expand p a).length = p.1.1 := by simp [expand]

theorem reach_time : ComputableInPolyTime (fun z : ReachInput => reach z.1.1 z.1.2 z.2) reachInputEnc maskEnc := by
  have x := id' (encIn := reachInputEnc)
  have n := x.fst'.fst'.fst'
  have h := unary_mul' (const 3) n
  exact iterateWith (step := expand) x.fst' n (fit_time n x.snd') expand_time h.polyBounded
    (by intro z i _; induction i with
        | zero => simp [fit,maskEnc,length_encList,Nat.mul_comm,Function.comp_def,List.map_const']
        | succ i ih =>
          rw [Function.iterate_succ_apply']
          simp [maskEnc,length_encList,expand_length,Nat.mul_comm])

section Bridge
open Finset PCTSP.ExecutableSupplementV7
variable {V E : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) (v : V ≃ Fin n) (k : E ≃ Fin m)

def reachNet : Net := encode (RuntimeOddCut.asWTAP g (∅ : Finset V) (by simp)) (fun _ => 0) v k

@[simp] theorem reachNet_n : (reachNet g v k).1 = n := rfl
@[simp] theorem reachNet_m : (reachNet g v k).2.length = m := encode_length _ _ _ _

theorem reachNet_record (e : E) :
    record (reachNet g v k) (k e).val = (((v (g.a e)).val,(v (g.b e)).val),0) := by
  simp [reachNet,record_spec,RuntimeOddCut.asWTAP]

theorem mask_touch (S : Finset V) (u : V) (e : E) :
    touchAt (reachNet g v k) (mask v S) (v u).val (k e).val = true ↔
      (g.a e = u ∧ g.b e ∈ S) ∨ (g.b e = u ∧ g.a e ∈ S) := by
  simp only [touchAt,reachNet_record,mask_get,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  simp [← Fin.ext_iff]

theorem stepAt_mask (F : Finset E) (S : Finset V) (u : V) :
    stepAt (reachNet g v k) (mask k F) (mask v S) (v u).val = true ↔
      u ∈ S ∨ ∃ e ∈ F, (g.a e = u ∧ g.b e ∈ S) ∨ (g.b e = u ∧ g.a e ∈ S) := by
  simp only [stepAt,reachNet_m,mask_get,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,
    List.mem_range,Bool.and_eq_true]
  apply or_congr_right
  constructor
  · rintro ⟨i,hi,hF,h⟩
    obtain ⟨e,he⟩ := k.surjective (⟨i,hi⟩ : Fin m)
    have h' : (k e).val = i := congrArg Fin.val he
    rw [← h',mask_get] at hF
    rw [← h', mask_touch g v k] at h
    exact ⟨e,of_decide_eq_true hF,h⟩
  · rintro ⟨e,he,h⟩
    exact ⟨(k e).val,(k e).isLt,by rw [mask_get]; exact decide_eq_true he,(mask_touch g v k _ _ _).mpr h⟩

theorem probe_some_iff (F : Finset E) (f : V → Option (Route V E)) (u : V) (e : E) :
    (probe g F f u e).isSome ↔
      e ∈ F ∧ ((g.a e = u ∧ (f (g.b e)).isSome) ∨ (g.b e = u ∧ (f (g.a e)).isSome)) := by
  by_cases he : e ∈ F <;> by_cases ha : g.a e = u <;> by_cases hb : g.b e = u <;>
    simp [probe,he,ha,hb]

theorem search_some_iff (F : Finset E) (f : V → Option (Route V E)) (u : V) (es : List E) :
    (search g F f u es).isSome ↔ ∃ e ∈ es, (probe g F f u e).isSome := by
  induction es with
  | nil => simp [ExecutableSupplementV7.search]
  | cons e es ih =>
    cases h : probe g F f u e <;> simp [ExecutableSupplementV7.search,h,ih]

theorem extend_some_iff (F : Finset E) (f : V → Option (Route V E)) (u : V)
    (es : List E) (he : ∀ e ∈ F, e ∈ es) :
    (extend g F es f u).isSome ↔ (f u).isSome ∨ ∃ e ∈ F,
      (g.a e = u ∧ (f (g.b e)).isSome) ∨ (g.b e = u ∧ (f (g.a e)).isSome) := by
  cases h : f u with
  | some p => simp [extend,h]
  | none =>
    simp only [extend,h,Option.isSome_none,Bool.false_eq_true,false_or,search_some_iff,probe_some_iff]
    constructor
    · rintro ⟨e,hes,hF,hh⟩
      exact ⟨e,hF,hh⟩
    · rintro ⟨e,hF,hh⟩
      exact ⟨e,he e hF,hF,hh⟩

theorem seen_succ (F : Finset E) (R S : Finset V) (vs : List V) (es : List E)
    (hv : ∀ u, u ∈ vs) (he : ∀ e ∈ F, e ∈ es) (l : ℕ)
    (hs : S = seen g F R vs es l) (u : V) :
    u ∈ seen g F R vs es (l+1) ↔
      u ∈ S ∨ ∃ e ∈ F, (g.a e = u ∧ g.b e ∈ S) ∨ (g.b e = u ∧ g.a e ∈ S) := by
  rw [hs,mem_seen,routes,lookup_tabulate,ite_eq_left (hv u),extend_some_iff g F _ _ es he]
  simp only [mem_seen]

/-- Mask round-by-round refinement; the raw reachability tape represents
exactly those vertices having a route in the typed BFS table. -/
theorem rounds_spec (F : Finset E) (R : Finset V) (vs : List V) (es : List E)
    (hv : ∀ u, u ∈ vs) (he : ∀ e ∈ F, e ∈ es) (l : ℕ) :
    (expand (reachNet g v k,mask k F))^[l] (mask v R) = mask v (seen g F R vs es l) := by
  induction l with
  | zero =>
    simp only [Function.iterate_zero_apply]
    congr 1
    ext u
    simp [mem_seen,routes,lookup_tabulate,hv u]
  | succ l ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [expand,reachNet_n]
    unfold mask
    apply WTAP.Frontier.Codec.tabulate
    intro i
    obtain ⟨u,rfl⟩ := v.surjective i
    change stepAt (reachNet g v k) (mask k F) (mask v (seen g F R vs es l)) (v u).val =
      decide (v.symm (v u) ∈ seen g F R vs es (l+1))
    rw [v.symm_apply_apply]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,stepAt_mask]
    exact (seen_succ g F R _ vs es hv he l rfl u).symm

theorem fit_mask (R : Finset V) : fit n (mask v R) = mask v R := by
  unfold fit mask
  apply WTAP.Frontier.Codec.tabulate
  intro i
  simp

/-- Fixed-depth reachability agrees with the existing certified typed
BFS used by forest restoration and parity-copy computation. -/
theorem reach_spec (F : Finset E) (R : Finset V) (vs : List V) (es : List E)
    (hv : ∀ u, u ∈ vs) (he : ∀ e ∈ F, e ∈ es) :
    reach (reachNet g v k) (mask k F) (mask v R) =
      mask v (seen g F R vs es (Fintype.card V)) := by
  have hc : Fintype.card V = n := (Fintype.card_congr v).trans (Fintype.card_fin n)
  rw [hc]
  simp only [reach,reachNet_n,fit_mask]
  exact rounds_spec g v k F R vs es hv he n

end Bridge
#print axioms reach_time
#print axioms reach_spec
end PCTSP.RuntimeRestore
