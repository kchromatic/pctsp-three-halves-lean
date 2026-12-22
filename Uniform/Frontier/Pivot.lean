module

public import Mathlib.Data.List.GetD
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
public import CslibFrontier.Tactic.PolyTime

@[expose] public section


/-!
Independent Lean 4.37 experiment. Columns represent outcomes and the rows
represent the constant, link and coverage statistics. On a wide table a
single polynomial-time machine returns a nonzero direction preserving every
statistic. The input here is an explicit table, before linking to WTAP.
-/
namespace WTAP.Frontier
open Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime

def direction (M : RatTable) : List ℚ := (ratKernelBasis M).getD 0 []

theorem direction_time :
    ComputableInPolyTime direction RatTable.enc (encList encRat) := by
  exact listGetD_binary [] ratKernelBasis_computableInPolyTime (const 0)

def vec (M : RatTable) (i : Fin M.numCols) : ℚ := (direction M).getD i.val 0

theorem direction_spec (M : RatTable) (wide : M.numRows < M.numCols) :
    vec M ≠ 0 ∧ M.toMatrix.mulVec (vec M) = 0 := by
  obtain ⟨_,_,_,_,hr,_,_,_,_,_,hlen,indep,span⟩ := rationalElim_spec M
  have bound : M.toMatrix.rank ≤ M.numRows := by
    simpa using M.toMatrix.rank_le_card_height
  have pos : 0 < (rationalElim M).kernelBasis.length := by
    rw [hlen,hr]
    omega
  let idx : Fin (rationalElim M).kernelBasis.length := ⟨0,pos⟩
  have v : vec M = fun j : Fin M.numCols =>
      (rationalElim M).kernelBasis[idx.val].getD j.val 0 := by
    funext j
    unfold vec direction ratKernelBasis
    rw [List.getD_eq_getElem _ _ pos]
  rw [v]
  refine ⟨indep.ne_zero idx,?_⟩
  rw [← Matrix.mulVecLin_apply,← LinearMap.mem_ker,← span]
  exact Submodule.subset_span (Set.mem_range_self idx)

theorem preserve (M : RatTable) (wide : M.numRows < M.numCols)
    (w : Fin M.numCols → ℚ) (t : ℚ) :
    M.toMatrix.mulVec (w - t • vec M) = M.toMatrix.mulVec w := by
  have h : M.toMatrix.mulVecLin (vec M) = 0 := (direction_spec M wide).2
  rw [← Matrix.mulVecLin_apply,← Matrix.mulVecLin_apply,map_sub,map_smul,h,smul_zero,sub_zero]

#print axioms direction_time
#print axioms direction_spec
#print axioms preserve

/-! ## One pivot, including the minimum ratio test and deletion -/

abbrev Instance := RatTable × List ℚ
def encInstance := encProd RatTable.enc (encList encRat)
def encPair := encProd encRat encRat

def entry (p : Instance) (i : ℕ) := (p.2.getD i 0, (direction p.1).getD i 0)
def pairs (p : Instance) := (List.range p.2.length).map (entry p)

theorem pairs_time : ComputableInPolyTime pairs encInstance (encList encPair) := by
  have hh := fst encInstance encUnary
  have hi := unary_to_binary.comp (snd encInstance encUnary)
  have hw := snd RatTable.enc (encList encRat)
  have hd := direction_time.comp (fst RatTable.enc (encList encRat))
  exact mapWithInput (f := entry) (range.comp ((length_list encRat).comp hw))
    ((listGetD_binary 0 (hw.comp hh) hi).prod (listGetD_binary 0 (hd.comp hh) hi))

def ratios (p : Instance) : List ℚ :=
  ((pairs p).filter fun z => decide (0 < z.2)).map (fun z => z.1 / z.2)

theorem ratios_time : ComputableInPolyTime ratios encInstance (encList encRat) := by
  have pos : ComputableInPolyTime (fun z : ℚ × ℚ => decide (0 < z.2)) encPair encBool :=
    rat_lt.comp ((const 0).prod (snd encRat encRat))
  exact (map rat_div).comp ((filter pos).comp pairs_time)

def limit (p : Instance) : ℚ := (ratios p).foldl min ((ratios p).getD 0 0)

theorem limit_time : ComputableInPolyTime limit encInstance encRat :=
  rat_listMinD.comp ((listGetD_binary 0 ratios_time (const 0)).prod ratios_time)

def shifted (p : Instance) : List ℚ :=
  (pairs p).map (fun z => z.1 - limit p * z.2)

theorem shifted_time : ComputableInPolyTime shifted encInstance (encList encRat) := by
  have calcTime : ComputableInPolyTime (fun u : ℚ × (ℚ × ℚ) => u.2.1 - u.1 * u.2.2)
      (encProd encRat encPair) encRat := by
    have h := snd encRat encPair
    exact rat_sub.comp (h.fst'.prod (rat_mul.comp ((fst encRat encPair).prod h.snd')))
  exact mapWith calcTime limit_time pairs_time

/-- Keep the original column index of every remaining entry. -/
def positive (w : List ℚ) :=
  ((List.range w.length).map fun i => (i,w.getD i 0)).filter fun z => decide (0 < z.2)

def pivot (p : Instance) := positive (shifted p)

theorem pivot_time :
    ComputableInPolyTime pivot encInstance (encList (encProd encUnary encRat)) := by
  have ht := snd (encList encRat) encUnary
  have hm := mapWithInput (f := fun w : List ℚ => fun i : ℕ => (i,w.getD i 0))
    (range.comp (length_list encRat)) (ht.prod
      (listGetD_binary (encA := encRat) 0 (fst (encList encRat) encUnary) (unary_to_binary.comp ht)))
  have hp : ComputableInPolyTime (fun z : ℕ × ℚ => decide (0 < z.2))
      (encProd encUnary encRat) encBool := rat_lt.comp ((const 0).prod (snd encUnary encRat))
  exact ((filter hp).comp hm).comp shifted_time

#print axioms pivot_time

private theorem fold_spec (l : List ℚ) (b : ℚ) :
    (l.foldl min b = b ∨ l.foldl min b ∈ l) ∧
      l.foldl min b ≤ b ∧ ∀ x ∈ l, l.foldl min b ≤ x := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons]
    obtain ⟨hm,hb,hl⟩ := ih (min b a)
    refine ⟨?_,hb.trans (min_le_left _ _),?_⟩
    · rcases hm with he|he
      · rw [he]
        rcases le_total b a with h|h
        · exact Or.inl (min_eq_left h)
        · exact Or.inr (List.mem_cons.mpr (.inl (min_eq_right h)))
      · exact Or.inr (List.mem_cons.mpr (.inr he))
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hb.trans (min_le_right _ _)
      · exact hl x hx

theorem limit_spec (p : Instance) (h : ratios p ≠ []) :
    limit p ∈ ratios p ∧ ∀ q ∈ ratios p, limit p ≤ q := by
  obtain ⟨hm,_,hl⟩ := fold_spec (ratios p) ((ratios p).getD 0 0)
  refine ⟨?_,hl⟩
  rcases hm with he|he
  · rw [limit,he,List.getD_eq_getElem _ _ (List.length_pos_iff.mpr h)]
    exact List.getElem_mem _
  · exact he

def weights (M : RatTable) (w : List ℚ) (i : Fin M.numCols) : ℚ := w.getD i.val 0

theorem mem_ratios (M : RatTable) (w : List ℚ) (hw : w.length = M.numCols) (q : ℚ) :
    q ∈ ratios (M,w) ↔ ∃ i : Fin M.numCols, 0 < vec M i ∧ weights M w i / vec M i = q := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h₁
    exact ⟨⟨i,hw ▸ List.mem_range.mp hi⟩,of_decide_eq_true h₂,rfl⟩
  · rintro ⟨i,hv,rfl⟩
    exact List.mem_map.mpr ⟨entry (M,w) i.val,List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨i.val,List.mem_range.mpr (hw.symm ▸ i.isLt),rfl⟩,
       decide_eq_true hv⟩,rfl⟩

theorem positive_entry (M : RatTable) (wide : M.numRows < M.numCols)
    (constant : ∃ r, ∀ j, M.toMatrix r j = 1) : ∃ i, 0 < vec M i := by
  obtain ⟨r,hr⟩ := constant
  obtain ⟨hne,ker⟩ := direction_spec M wide
  have zero : ∑ j, vec M j = 0 := by
    simpa only [Matrix.mulVec,dotProduct,hr,one_mul,Pi.zero_apply] using congrFun ker r
  by_contra! h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have lt : ∑ j, vec M j < 0 :=
    Finset.sum_neg' (fun j _ => h j) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (h i) hi⟩
  exact lt.ne zero

@[simp] theorem shifted_length (p : Instance) : (shifted p).length = p.2.length := by
  simp [shifted,pairs]

theorem shifted_eq (M : RatTable) (w : List ℚ) (hw : w.length = M.numCols) :
    weights M (shifted (M,w)) = weights M w - limit (M,w) • vec M := by
  funext i
  have hi : i.val < (shifted (M,w)).length := by simp [hw]
  unfold weights
  rw [List.getD_eq_getElem _ _ hi]
  simp only [shifted,pairs,List.getElem_map,List.getElem_range,entry,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,vec]

theorem shifted_spec (M : RatTable) (wide : M.numRows < M.numCols)
    (constant : ∃ r, ∀ j, M.toMatrix r j = 1)
    (w : List ℚ) (hw : w.length = M.numCols) (pos : ∀ i, 0 < weights M w i) :
    (∀ i, 0 ≤ weights M (shifted (M,w)) i) ∧ (∃ i, weights M (shifted (M,w)) i = 0) ∧
    M.toMatrix.mulVec (weights M (shifted (M,w))) = M.toMatrix.mulVec (weights M w) := by
  obtain ⟨i,hi⟩ := positive_entry M wide constant
  have mem := (mem_ratios M w hw _).mpr ⟨i,hi,rfl⟩
  obtain ⟨hm,hmin⟩ := limit_spec (M,w) (List.ne_nil_of_mem mem)
  obtain ⟨j,hj,hq⟩ := (mem_ratios M w hw _).mp hm
  have ht : 0 < limit (M,w) := hq ▸ div_pos (pos j) hj
  rw [shifted_eq M w hw]
  refine ⟨?_,⟨j,?_⟩,preserve M wide _ _⟩
  · intro l
    change 0 ≤ weights M w l - limit (M,w) * vec M l
    apply sub_nonneg.mpr
    by_cases h : 0 < vec M l
    · exact (le_div_iff₀ h).mp (hmin _ ((mem_ratios M w hw _).mpr ⟨l,h,rfl⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt h)).trans (pos l).le
  · change weights M w j - limit (M,w) * vec M j = 0
    rw [← hq,div_mul_cancel₀ _ hj.ne',sub_self]

theorem positive_mem (w : List ℚ) (i : ℕ) (q : ℚ) :
    (i,q) ∈ positive w ↔ i < w.length ∧ w.getD i 0 = q ∧ 0 < q := by
  simp [positive,and_assoc]

theorem positive_lt (w : List ℚ) (i : ℕ) (hi : i < w.length) (hz : w.getD i 0 = 0) :
    (positive w).length < w.length := by
  let l := (List.range w.length).map fun j => (j,w.getD j 0)
  have he : l.length = w.length := by simp [l]
  refine lt_of_lt_of_eq (b := l.length) ?_ he
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨(i,0),List.mem_map.mpr ⟨i,List.mem_range.mpr hi,Prod.ext rfl hz⟩,by simp⟩

theorem distinct (w : List ℚ) : ((positive w).map Prod.fst).Nodup := by
  let l := (List.range w.length).map fun i => (i,w.getD i 0)
  have incl : List.Sublist (positive w) l := List.filter_sublist
  have hn : (l.map Prod.fst).Nodup := by
    simpa [l,List.map_map,Function.comp_def] using List.nodup_range (n := w.length)
  exact hn.sublist (incl.map Prod.fst)

/-- Full specification of a single sparse pivot on rational weights.
Every output index is valid and occurs at most once. The represented
nonnegative vector preserves all rows, including total mass. -/
theorem pivot_spec (M : RatTable) (wide : M.numRows < M.numCols)
    (constant : ∃ r, ∀ j, M.toMatrix r j = 1)
    (w : List ℚ) (hw : w.length = M.numCols) (pos : ∀ i, 0 < weights M w i) :
    (pivot (M,w)).length < w.length ∧ ((pivot (M,w)).map Prod.fst).Nodup ∧
    ∃ v : Fin M.numCols → ℚ, (∀ i, 0 ≤ v i) ∧
      M.toMatrix.mulVec v = M.toMatrix.mulVec (weights M w) ∧
      ∀ i q, (i,q) ∈ pivot (M,w) ↔ ∃ h : i < M.numCols, v ⟨i,h⟩ = q ∧ 0 < q := by
  obtain ⟨hn,⟨j,hj⟩,hp⟩ := shifted_spec M wide constant w hw pos
  have size : (shifted (M,w)).length = M.numCols := (shifted_length _).trans hw
  refine ⟨?_,distinct _,_,hn,hp,?_⟩
  · have hlt : j.val < (shifted (M,w)).length := size.symm ▸ j.isLt
    exact (positive_lt _ _ hlt hj).trans_eq (shifted_length _)
  · intro i q
    rw [pivot,positive_mem,size]
    constructor
    · exact fun ⟨h,he,hq⟩ => ⟨h,he,hq⟩
    · exact fun ⟨h,he,hq⟩ => ⟨h,he,hq⟩

#print axioms pivot_spec
end WTAP.Frontier
