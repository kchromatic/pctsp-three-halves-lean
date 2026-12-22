module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimePipelineCorrectV9
public import PCTSP.RealMixed

@[expose] public section

/-! Native labelled-chain compiler for mixed vertex and edge prizes. The
number `k` of interior vertices per edge is fixed; the proof in fact uses
only ordinary unary arithmetic and binary rational arithmetic. -/
namespace PCTSP.RuntimeMixed
open Finset Model Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow
open Edges
attribute [local instance] Edges.prodType Edges.sumType
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option quotPrecheck false

abbrev Input := RuntimeInputV9.Input × List ℚ
abbrev inputEnc := encProd RuntimeInputV9.inputEnc RuntimeInputV9.ratListEnc
structure InputValid (p : Input) : Prop where
  base : RuntimeInputV9.Valid p.1
  edgePrizeLen : p.2.length = RuntimeInputV9.m p.1
  edgePrizeNonneg : ∀ a ∈ p.2, 0 ≤ a

def edgePrize (p : Input) (e : Fin (RuntimeInputV9.m p.1)) : ℚ :=
  p.2.getD e.val 0

theorem edgePrize_nonneg (p : Input) (h : InputValid p) (e : Fin (RuntimeInputV9.m p.1)) :
    0 ≤ edgePrize p e := by
  unfold edgePrize
  rw [List.getD_eq_getElem _ _ (by rw [h.edgePrizeLen]; exact e.isLt)]
  exact h.edgePrizeNonneg _ (List.getElem_mem _)

abbrev nv (p : Input) := RuntimeInputV9.n p.1
abbrev ne (p : Input) := RuntimeInputV9.m p.1

def rawSite (k : ℕ) (p : Input) (e i : ℕ) : ℕ :=
  if i = 0 then (RuntimeInputV9.ends p.1 e).1
  else if i ≤ k then nv p + e*k+(i-1)
  else (RuntimeInputV9.ends p.1 e).2

def rawEdge (k : ℕ) (p : Input) (j : ℕ) : ℕ × ℕ :=
  (rawSite k p (j/(k+1)) (j%(k+1)),rawSite k p (j/(k+1)) (j%(k+1)+1))
def rawCost (k : ℕ) (p : Input) (j : ℕ) : ℚ :=
  (RuntimeInputV9.costs p.1).getD (j/(k+1)) 0 / ((k : ℚ)+1)
def rawPrize (k : ℕ) (p : Input) (i : ℕ) : ℚ :=
  if i < nv p then (RuntimeInputV9.prizes p.1).getD i 0
  else p.2.getD ((i - nv p)/k) 0 / (k : ℚ)

def split (k : ℕ) (p : Input) : RuntimeInputV9.Input :=
  ((nv p + ne p*k,(List.range (ne p*(k+1))).map (rawEdge k p)),
    (RuntimeInputV9.root p.1, ((List.range (ne p*(k+1))).map (rawCost k p),
      (List.range (nv p+ne p*k)).map (rawPrize k p))))

theorem rawSite_time (k : ℕ) : ComputableInPolyTime
    (fun z : (Input × ℕ) × ℕ => rawSite k z.1.1 z.1.2 z.2)
    (encProd (encProd inputEnc encUnary) encUnary) encUnary := by
  let x := id' (encIn := encProd (encProd inputEnc encUnary) encUnary)
  let p := x.fst'.fst'.fst'
  let e := x.fst'.snd'
  let i := x.snd'
  have ab := RuntimeInputV9.ends_time.comp (p.prod e)
  have t := unary_add' (unary_add' (RuntimeInputV9.n_time.comp p) (unary_mul' e (const k))) (unary_sub' i (const 1))
  apply ((i.decide_eq' (const 0)).ite ab.fst' ((unary_le' i (const k)).ite t ab.snd')).of_enc_eq
  intro z
  simp [rawSite]

theorem rawEdge_time (k : ℕ) : ComputableInPolyTime
    (fun z : Input × ℕ => rawEdge k z.1 z.2)
    (encProd inputEnc encUnary) (encProd encUnary encUnary) := by
  let p := fst inputEnc encUnary
  let j := snd inputEnc encUnary
  have d := unary_div' j (const (k+1))
  have i := unary_mod' j (const (k+1))
  exact (rawSite_time k |>.comp ((p.prod d).prod i)).prod
    (rawSite_time k |>.comp ((p.prod d).prod (unary_add' i (const 1))))

theorem rawCost_time (k : ℕ) : ComputableInPolyTime
    (fun z : Input × ℕ => rawCost k z.1 z.2) (encProd inputEnc encUnary) encRat := by
  let p := fst inputEnc encUnary
  let j := snd inputEnc encUnary
  exact rat_div' (listGetDWithInput (RuntimeInputV9.costs_time.comp p.fst')
    (unary_div' j (const (k+1))) 0) (const ((k : ℚ)+1))

theorem rawPrize_time (k : ℕ) : ComputableInPolyTime
    (fun z : Input × ℕ => rawPrize k z.1 z.2) (encProd inputEnc encUnary) encRat := by
  let p := fst inputEnc encUnary
  let i := snd inputEnc encUnary
  have v := RuntimeInputV9.n_time.comp p.fst'
  apply ((unary_lt' i v).ite (listGetDWithInput (RuntimeInputV9.prizes_time.comp p.fst') i 0)
    (rat_div' (listGetDWithInput p.snd' (unary_div' (unary_sub' i v) (const k)) 0) (const (k:ℚ)))).of_enc_eq
  intro z
  simp [rawPrize]

theorem split_time (k : ℕ) : ComputableInPolyTime (split k) inputEnc RuntimeInputV9.inputEnc := by
  let p := fst RuntimeInputV9.inputEnc RuntimeInputV9.ratListEnc
  have n := unary_add' (RuntimeInputV9.n_time.comp p) (unary_mul' (RuntimeInputV9.m_time.comp p) (const k))
  have m := unary_mul' (RuntimeInputV9.m_time.comp p) (const (k+1))
  exact (n.prod (listTabulate m (rawEdge_time k))).prod
    ((RuntimeInputV9.root_time.comp p).prod ((listTabulate m (rawCost_time k)).prod (listTabulate n (rawPrize_time k))))

@[simp] theorem n_split (k : ℕ) (p : Input) : RuntimeInputV9.n (split k p) = nv p + ne p*k := rfl
@[simp] theorem m_split (k : ℕ) (p : Input) : RuntimeInputV9.m (split k p) = ne p*(k+1) := by simp [split,RuntimeInputV9.m]
@[simp] theorem root_split (k : ℕ) (p : Input) : RuntimeInputV9.root (split k p) = RuntimeInputV9.root p.1 := rfl

abbrev V (p : Input) := Fin (nv p)
abbrev E (p : Input) := Fin (ne p)
abbrev newV (k : ℕ) (p : Input) := Edges.Nodes (V p) (E p) k
abbrev newE (k : ℕ) (p : Input) := Edges.Links (E p) k

def vLabel (k : ℕ) (p : Input) : newV k p ≃ Fin (RuntimeInputV9.n (split k p)) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def eLabel (k : ℕ) (p : Input) : newE k p ≃ Fin (RuntimeInputV9.m (split k p)) :=
  finProdFinEquiv.trans (finCongr ((m_split k p).symm))

@[simp] theorem vLabel_old (k : ℕ) (p : Input) (v : V p) :
    (vLabel k p (.inl v)).val = v.val := rfl
@[simp] theorem vLabel_new (k : ℕ) (p : Input) (e : E p) (i : Fin k) :
    (vLabel k p (.inr (e,i))).val = nv p + e.val*k+i.val := by
  change nv p + (i.val + k*e.val) = _
  ring
@[simp] theorem eLabel_val (k : ℕ) (p : Input) (e : E p) (i : Fin (k+1)) :
    (eLabel k p (e,i)).val = e.val*(k+1)+i.val := by
  simp [eLabel,finProdFinEquiv,Nat.add_comm,Nat.mul_comm]

variable (k : ℕ) (p : Input) (h : InputValid p)
local notation "g" => RuntimeInputV9.typedGraph p.1 h.base
local notation "r" => RuntimeInputV9.typedRoot p.1 h.base
local notation "c" => RuntimeInputV9.typedCost p.1
local notation "π" => RuntimeInputV9.typedPrize p.1
local notation "a" => edgePrize p

/-- The non-dependent raw site calculation agrees at every position with
 the mathematical subdivision site. -/
theorem rawSite_spec (e : E p) (i : ℕ) :
    rawSite k p e.val i = (vLabel k p (Edges.site g k e i)).val := by
  have he := RuntimeInputV9.rawNet_typedEnds p.1 h.base e
  rw [RuntimeInputV9.rawNet_record] at he
  have hends : RuntimeInputV9.ends p.1 e.val = (((g).a e).val,((g).b e).val) := he
  cases i with
  | zero =>
    simp only [rawSite,Edges.site,if_pos rfl,hends]
    exact (vLabel_old k p ((g).a e)).symm
  | succ i =>
    by_cases hi : i < k
    · have hle : i+1 ≤ k := by omega
      simp only [rawSite,Edges.site,Nat.succ_ne_zero,if_false,hle,if_true,Nat.succ_sub_one,dif_pos hi]
      exact (vLabel_new k p e ⟨i,hi⟩).symm
    · have hle : ¬ i+1 ≤ k := by omega
      simp only [rawSite,Edges.site,Nat.succ_ne_zero,if_false,hle,if_neg, dif_neg hi,hends]
      exact (vLabel_old k p ((g).b e)).symm

theorem rawEdge_spec (e : E p) (i : Fin (k+1)) :
    rawEdge k p (eLabel k p (e,i)).val =
      ((vLabel k p ((Edges.subdivide g k).a (e,i))).val,
        (vLabel k p ((Edges.subdivide g k).b (e,i))).val) := by
  rw [eLabel_val]
  have hd : (e.val*(k+1)+i.val)/(k+1) = e.val := by
    rw [Nat.mul_comm e.val, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt i.isLt,zero_add]
  have hm : (e.val*(k+1)+i.val)%(k+1) = i.val := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt i.isLt]
  simp [rawEdge,hd,hm,Edges.subdivide,rawSite_spec k p h]

include h in theorem split_valid : RuntimeInputV9.Valid (split k p) := by
  refine ⟨by simpa using Nat.lt_of_lt_of_le h.base.root_lt (Nat.le_add_right (nv p) (ne p*k)),?_,?_,?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    have hi' : i < RuntimeInputV9.m (split k p) := by simpa using hi
    obtain ⟨⟨e,j⟩,he⟩ := (eLabel k p).surjective ⟨i,hi'⟩
    change (rawEdge k p i).1 < RuntimeInputV9.n (split k p) ∧ _
    rw [← show (eLabel k p (e,j)).val = i from congrArg Fin.val he, rawEdge_spec k p h]
    exact ⟨Fin.isLt _,Fin.isLt _⟩
  · simp [split,RuntimeInputV9.costs,RuntimeInputV9.m]
  · simp [split,RuntimeInputV9.prizes,RuntimeInputV9.n]
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    unfold rawCost
    apply div_nonneg _ (by positivity)
    by_cases hi' : i/(k+1) < (RuntimeInputV9.costs p.1).length
    · rw [List.getD_eq_getElem _ _ hi']; exact h.base.costs_nonneg _ (List.getElem_mem _)
    · simp [List.getD, List.getElem?_eq_none_iff.mpr (by omega : (RuntimeInputV9.costs p.1).length ≤ i/(k+1))]
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    unfold rawPrize
    split
    · next hi' =>
      have hb : i < (RuntimeInputV9.prizes p.1).length := by simpa [h.base.prizes_len] using hi'
      rw [List.getD_eq_getElem _ _ hb]; exact h.base.prizes_nonneg _ (List.getElem_mem _)
    · apply div_nonneg _ (by positivity)
      by_cases hi' : (i - nv p)/k < p.2.length
      · rw [List.getD_eq_getElem _ _ hi']; exact h.edgePrizeNonneg _ (List.getElem_mem _)
      · simp [List.getD, List.getElem?_eq_none_iff.mpr (by omega : p.2.length ≤ (i - nv p)/k)]

end PCTSP.RuntimeMixed
