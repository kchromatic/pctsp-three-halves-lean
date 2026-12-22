module

public import PCTSP.RuntimeLPV8
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial

@[expose] public section

/-!
Native finite-list compilation of a rational affine matrix to the WTAP
signed homogeneous matrix format. The right-hand side is first in each
rational row. Both width and bit-budget are encoded in unary; all rational
and integer matrix entries are encoded in binary.
-/
namespace PCTSP.CompactLPSolverV8
open Finset
open Turing.MultiTapeTM ComputableInPolyTime

abbrev AffineTape := ℕ × ℕ × List (List ℚ)
abbrev affineTapeEnc := encProd encUnary (encProd encUnary (encList (encList encRat)))

def rowDen (row : List ℚ) : ℤ :=
  (row.map fun q => (q.den : ℤ)).prod

def scaleRow (row : List ℚ) : List ℤ :=
  row.map fun q => ((rowDen row : ℚ) * q).num

theorem rowDen_time :
    ComputableInPolyTime rowDen (encList encRat) encIntBin :=
  intBin_prod.comp (map (intBin_natCast.comp rat_den))

theorem scaleRow_time :
    ComputableInPolyTime scaleRow (encList encRat) (encList encIntBin) := by
  unfold scaleRow
  refine mapWithInput id' ?_
  exact rat_num.comp (rat_mul' (rat_intCast.comp (rowDen_time.comp (fst _ _))) (snd _ _))

/-- The nonzero homogenizer is enforced by one bounded sum equation.
Only binary-sized arithmetic is used for the numerical coefficient. -/
def capInt (k n m : ℕ) : ℤ :=
  (n : ℤ) * ((n.factorial : ℤ) * ((m : ℤ) * ((2 : ℤ)^(k*(n+1)))^2 + 1)^n)

def chartCap (t : AffineTape) : ℤ := capInt t.1 t.2.1 t.2.2.length

theorem chartCap_time : ComputableInPolyTime chartCap affineTapeEnc encIntBin := by
  unfold chartCap capInt
  have hk : ComputableInPolyTime (fun t : AffineTape => t.1) affineTapeEnc encUnary := fst _ _
  have hn : ComputableInPolyTime (fun t : AffineTape => t.2.1) affineTapeEnc encUnary := (snd _ _).fst'
  have hm : ComputableInPolyTime (fun t : AffineTape => t.2.2.length) affineTapeEnc encUnary :=
    length_list' (snd _ _).snd'
  have hexp := unary_mul' hk (unary_add' hn (const 1))
  have hB := intBin_pow' (const (2 : ℤ)) hexp
  have hC := intBin_add' (intBin_mul' (intBin_natCast_unary.comp hm)
    (intBin_pow' hB (const 2))) (const 1)
  exact intBin_mul' (intBin_natCast_unary.comp hn)
    (intBin_mul' (intBin_natCast.comp (binary_factorial.comp hn)) (intBin_pow' hC hn))

def normalizedRow (row : List ℚ) : List ℤ :=
  let s := scaleRow row
  (-(s.headD 0)) :: 0 :: s.tail

theorem normalizedRow_time :
    ComputableInPolyTime normalizedRow (encList encRat) (encList encIntBin) := by
  unfold normalizedRow
  have hh := intBin_neg.comp (listHeadDWithInput scaleRow_time (const 0))
  exact (ComputableInPolyTime.cons _).comp (hh.prod ((ComputableInPolyTime.cons _).comp ((const (0:ℤ)).prod ((listTail _).comp scaleRow_time))))

def compileAffine (t : AffineTape) : WTAP.Frontier.Hom.Data :=
  (t.2.1 + 2,
    (-chartCap t :: List.replicate (t.2.1+1) 1) :: t.2.2.map normalizedRow)

theorem compileAffine_time :
    ComputableInPolyTime compileAffine affineTapeEnc WTAP.Frontier.Hom.dataEnc := by
  unfold compileAffine
  have hn : ComputableInPolyTime (fun t : AffineTape => t.2.1) affineTapeEnc encUnary := (snd _ _).fst'
  have hfirst := (ComputableInPolyTime.cons _).comp ((intBin_neg.comp chartCap_time).prod
      (replicate (unary_add' hn (const 1)) (const (1 : ℤ))))
  exact (unary_add' hn (const 2)).prod
    ((ComputableInPolyTime.cons _).comp (hfirst.prod ((map normalizedRow_time).comp (snd _ _).snd')))

def solveAffineTape (t : AffineTape) : Bool × List ℚ := solveRaw (compileAffine t)

theorem solveAffineTape_time : ComputableInPolyTime solveAffineTape affineTapeEnc
    (encProd encBool (encList encRat)) :=
  solveRaw_time.comp compileAffine_time

/-- Mathematical serialization of an affine system using supplied orders. -/
def affineTape {K L : Type} (A : K → L → ℚ) (b : K → ℚ) (k : ℕ)
    (cols : List L) (rows : List K) : AffineTape :=
  (k, cols.length, rows.map fun i => b i :: cols.map (A i))

private theorem enum_length {A : Type} [Fintype A] (l : List A) (hn : l.Nodup)
    (he : ∀ a, a ∈ l) : l.length = Fintype.card A := by
  classical
  have h : l.toFinset = univ := by ext a; simp [he]
  rw [← List.toFinset_card_of_nodup hn, h, card_univ]

private theorem den_augmented {K L : Type} [Fintype L] (A : K → L → ℚ) (b : K → ℚ)
    (cols : List L) (hn : cols.Nodup) (he : ∀ j, j ∈ cols) (i : K) :
    rowDen (b i :: cols.map (A i)) = (scale (augmented A b i) : ℤ) := by
  classical
  let f : L → ℤ := fun j => ((A i j).den : ℤ)
  have heq : cols.toFinset = univ := by ext j; simp [he]
  have hprod : (cols.map f).prod = ∏ j, f j := by
    rw [← List.prod_toFinset f hn, heq]
  simp only [rowDen,List.map_cons,List.map_map,List.prod_cons,Function.comp_def,scale,
    Fintype.prod_option,augmented,Nat.cast_mul,Nat.cast_prod]
  rw [← hprod]

private theorem scale_augmented {K L : Type} [Fintype L] [DecidableEq L]
    (A : K → L → ℚ) (b : K → ℚ) (cols : List L) (hn : cols.Nodup)
    (he : ∀ j, j ∈ cols) (i : K) :
    scaleRow (b i :: cols.map (A i)) = intB A b i :: cols.map (intA A b i) := by
  unfold scaleRow
  rw [den_augmented A b cols hn he i]
  simp only [List.map_cons,List.map_map,Function.comp_def]
  congr 1
  · have hh := intEntry_cast (augmented A b i) none
    push_cast
    rw [← show (augmented A b i none) = b i from rfl, ← hh, Rat.num_intCast]
    rfl
  · apply List.map_congr_left
    intro j _
    have hh := intEntry_cast (augmented A b i) (some j)
    push_cast
    rw [← show (augmented A b i (some j)) = A i j from rfl, ← hh, Rat.num_intCast]
    rfl

/-- Explicit list compiler exactly realizes the homogeneous chart, for
arbitrary duplicate-free exhaustive index orders. -/
theorem compileAffine_eq {K L : Type} [Fintype K] [Fintype L] [DecidableEq L]
    (A : K → L → ℚ) (b : K → ℚ) (k : ℕ) (cols : List L) (rows : List K)
    (hn : cols.Nodup) (he : ∀ j, j ∈ cols) (hr : rows.Nodup) (hd : ∀ i, i ∈ rows) :
    compileAffine (affineTape A b k cols rows) =
      encode (columns cols) (equations rows)
        (chartMatrix (intA A b) (intB A b)
          (chartBound (K:=K) (L:=L) (2^(k*(Fintype.card L+1))))) := by
  have hcols := enum_length cols hn he
  have hrows := enum_length rows hr hd
  have hcap : chartCap (affineTape A b k cols rows) =
      (chartBound (K:=K) (L:=L) (2^(k*(Fintype.card L+1))) : ℤ) := by
    simp [chartCap,affineTape,capInt,hcols,hrows,chartBound]
  unfold compileAffine encode columns equations
  rw [hcap]
  simp only [affineTape,List.length_cons,List.length_map,List.map_cons,List.map_map,
    Function.comp_def,chartMatrix]
  congr 2
  · rw [List.replicate_succ]
    simp [List.map_const']
  · apply List.map_congr_left
    intro i _
    simp [normalizedRow,scale_augmented A b cols hn he i]

open Model CompactRootFlowV7

/-- The native compiler realizes exactly the existing rootData matrix. -/
theorem compileAffine_root {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ) (k : ℕ)
    (cols : List (RootVar V E)) (rows : List (RootRow V E))
    (hn : cols.Nodup) (he : ∀ j, j ∈ cols) (hr : rows.Nodup) (hd : ∀ i, i ∈ rows) :
    compileAffine (affineTape (rootA g r c π) (rootB c π) k cols rows) =
      rootData g r c π k (columns cols) (equations rows) := by
  exact compileAffine_eq _ _ _ _ _ hn he hr hd

/-- The actual polynomial-time affine-tape algorithm returns an optimal
rooted-cut point, comparing to arbitrary real feasible points. -/
theorem solveAffineTape_root_spec {V E : Type} [DecidableEq V] [DecidableEq E]
    [Fintype V] [Fintype E]
    (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (k : ℕ) (hk : 1 ≤ k) (hc : ∀ e, RatBits k (c e)) (hp : ∀ v, RatBits k (π v))
    (hcn : ∀ e, 0 ≤ c e) (hpn : ∀ v, 0 ≤ π v)
    (cols : List (RootVar V E)) (rows : List (RootRow V E))
    (hn : cols.Nodup) (he : ∀ j, j ∈ cols) (hr : rows.Nodup) (hd : ∀ i, i ∈ rows) :
    ∃ z, solveAffineTape (affineTape (rootA g r c π) (rootB c π) k cols rows)
        = (true, cols.map z) ∧
      let p : Var V E → ℚ := fun j => z (.inl j)
      Model.Feasible g r (xcoord p) (ycoord p) ∧
        ∀ x' y', Model.RealFeasible g r x' y' →
          (Model.lp c π (ycoord p) (xcoord p) : ℝ) ≤ realLP c π y' x' := by
  unfold solveAffineTape
  rw [compileAffine_root g r c π k cols rows hn he hr hd]
  exact solveRaw_spec g r c π k hk hc hp hcn hpn cols rows hn he hr hd

/-- Serialized dimensions, including both extra homogeneous coordinates
and the additional chart row. -/
theorem compileAffine_dimensions {K L : Type} (A : K → L → ℚ) (b : K → ℚ)
    (k : ℕ) (cols : List L) (rows : List K) :
    (compileAffine (affineTape A b k cols rows)).1 = cols.length + 2 ∧
    (compileAffine (affineTape A b k cols rows)).2.length = rows.length + 1 ∧
    ∀ row ∈ (compileAffine (affineTape A b k cols rows)).2,
      row.length = cols.length + 2 := by
  unfold compileAffine affineTape
  refine ⟨rfl, by simp, ?_⟩
  intro row h
  simp only [List.mem_cons, List.mem_map, List.map_map, Function.comp_def] at h
  rcases h with rfl | ⟨i,hi,rfl⟩
  · simp
  · simp [normalizedRow, scaleRow]

#print axioms compileAffine_time
#print axioms compileAffine_eq
#print axioms solveAffineTape_time
#print axioms solveAffineTape_root_spec

end PCTSP.CompactLPSolverV8
