module

public import PCTSP.CompactLPNormalV8

@[expose] public section

namespace PCTSP.CompactLPSolverV8
open Finset Model CompactRootFlowV7
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- At most k+1 binary magnitude bits for numerator and denominator. -/
def RatBits (k : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ 2^k ∧ q.den ≤ 2^k

theorem RatBits.neg {k : ℕ} {q : ℚ} (h : RatBits k q) : RatBits k (-q) := by
  simpa [RatBits] using h

theorem RatBits.zero (k : ℕ) : RatBits k 0 := by
  simp [RatBits]
  exact Nat.one_le_pow _ _ (by decide)

theorem RatBits.one (k : ℕ) : RatBits k 1 := by
  simp [RatBits]
  exact Nat.one_le_pow _ _ (by decide)

abbrev RootVar (V E : Type) := AffVar (Row V E) (Var V E)
abbrev RootRow (V E : Type) := AffRow (Row V E) (Var V E)

instance rootVarEq : DecidableEq (RootVar V E) := by
  letI : DecidableEq (Var V E) := inferInstance
  letI : DecidableEq (Row V E) := inferInstance
  change DecidableEq (Var V E ⊕ (Row V E ⊕ Row V E))
  infer_instance

def rootA (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ) :
    RootRow V E → RootVar V E → ℚ :=
  affineA (lpA g r) lpB (obj c π)

def rootB (c : E → ℚ) (π : V → ℚ) : RootRow V E → ℚ :=
  affineB lpB (obj c π)

def rootIntA (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ) :=
  intA (rootA g r c π) (rootB c π)

def rootIntB (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ) :=
  intB (rootA g r c π) (rootB c π)

def rootBound (V E : Type) [Fintype V] [Fintype E] (k : ℕ) : ℕ :=
  2^(k*(Fintype.card (RootVar V E)+1))

omit [Fintype V] [Fintype E] in
theorem root_raw_bits (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (k : ℕ) (hk : 1 ≤ k)
    (hc : ∀ e, RatBits k (c e)) (hp : ∀ v, RatBits k (π v)) :
    ∀ i j, RatBits k (augmented (rootA g r c π) (rootB c π) i j) := by
  have hc' (i : Row V E) (j : Var V E) : RatBits k (lpA g r i j) := by
    obtain ⟨hn,hd⟩ := coefficient_small g r i j
    refine ⟨hn.trans ?_,?_⟩
    · have hh : (2:ℕ)^1 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
      simpa using hh
    · change (coefficient g r i j).den ≤ 2^k
      rw [hd]; exact Nat.one_le_pow _ _ (by decide)
  have hb' (i : Row V E) : RatBits k (lpB i) := by
    obtain ⟨hn,hd⟩ := constant_small i
    exact ⟨hn.trans (Nat.one_le_pow _ _ (by decide)),hd ▸ Nat.one_le_pow _ _ (by decide)⟩
  have ho : ∀ j, RatBits k (obj c π j) := by
    rintro (e|v|⟨t,e,b⟩)
    · exact hc e
    · exact (hp v).neg
    · exact RatBits.zero _
  rintro (i|j|u) (_|(p|s|t))
  all_goals simp only [rootA,rootB,augmented,affineA,affineB,pack,
    Sum.elim_inl,Sum.elim_inr]
  all_goals try split_ifs
  all_goals first | exact hc' _ _ | exact hb' _ | exact (hb' _).neg | exact ho _ |
    exact RatBits.zero _ | exact (RatBits.one _).neg

theorem root_integer_bits (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (k : ℕ) (hk : 1 ≤ k) (hc : ∀ e, RatBits k (c e)) (hp : ∀ v, RatBits k (π v)) :
    (∀ i j, (rootIntA g r c π i j).natAbs ≤ rootBound V E k) ∧
      ∀ i, (rootIntB g r c π i).natAbs ≤ rootBound V E k :=
  cleared_bits _ _ k (fun i j => (root_raw_bits g r c π k hk hc hp i j).1)
    (fun i j => (root_raw_bits g r c π k hk hc hp i j).2)

def rootNormal (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ) (k : ℕ) :
    Option (Option (RootVar V E)) → Option (RootRow V E) → ℤ :=
  chartMatrix (rootIntA g r c π) (rootIntB g r c π)
    (chartBound (K:=RootRow V E) (L:=RootVar V E) (rootBound V E k))

/-- The actual matrix orientation used by WTAP: homogeneous coordinates
index its first argument; homogeneous equations index its second. -/
def rootData (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ) (k : ℕ)
    (cols : List (Option (Option (RootVar V E))))
    (rows : List (Option (RootRow V E))) : HomData :=
  encode cols rows (rootNormal g r c π k)

omit [DecidableEq V] [DecidableEq E] in
/-- Full normalized matrix dimensions as explicit graph-polynomial expressions. -/
theorem root_dimensions :
    let n := Fintype.card V
    let m := Fintype.card E
    let X := m+n+2*n*m
    let R := m+2*n+2+4*n*m+2*n^2
    Fintype.card (Option (Option (RootVar V E))) = X+2*R+2 ∧
      Fintype.card (Option (RootRow V E)) = R+X+2 := by
  have h := affine_dimension (Row V E) (Var V E)
  have hX := variable_count (V:=V) (E:=E)
  have hR := row_count (V:=V) (E:=E)
  dsimp only
  rw [Fintype.card_option,Fintype.card_option,Fintype.card_option]
  change Fintype.card (AffVar (Row V E) (Var V E)) + 1 + 1 = _ ∧
    Fintype.card (AffRow (Row V E) (Var V E)) + 1 = _
  rw [h.1,h.2,hX,hR]
  constructor <;> ring

/-- Polynomial bound on each homogeneous coefficient's binary magnitude
in terms of k and actual compact-system dimensions. -/
theorem root_normal_bits (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (k : ℕ) (hk : 1 ≤ k) (hc : ∀ e, RatBits k (c e)) (hp : ∀ v, RatBits k (π v)) :
    let a := Fintype.card (RootVar V E)
    let b := Fintype.card (RootRow V E)
    let k' := k*(a+1)
    ∀ j i, (rootNormal g r c π k j i).natAbs ≤ 2^(k'+a+a^2+(b+2*k'+1)*a) := by
  obtain ⟨hA,hb⟩ := root_integer_bits g r c π k hk hc hp
  exact chart_matrix_bits _ _ le_rfl hA hb

/-- Every valid returned normalized vector yields a rational optimal
rooted LP point, also comparing against arbitrary real feasible points. -/
theorem root_decode_correct {g : Graph V E} {r : V} {c : E → ℚ} {π : V → ℚ}
    {k : ℕ} {q : Option (Option (RootVar V E)) → ℚ} (h : Normal (rootNormal g r c π k) q)
    (hc : ∀ e, 0 ≤ c e) (hp : ∀ v, 0 ≤ π v) :
    let p : Var V E → ℚ := fun j => decode q (.inl j)
    0 < q none ∧ Model.Feasible g r (xcoord p) (ycoord p) ∧
      ∀ x' y', Model.RealFeasible g r x' y' →
        (Model.lp c π (ycoord p) (xcoord p) : ℝ) ≤ realLP c π y' x' := by
  obtain ⟨hpos,hvalid⟩ := chart_decode h
  have ha := (clear_iff (rootA g r c π) (rootB c π) (decode q)).1 hvalid
  exact ⟨hpos, root_affine_correct hc hp _ ha⟩

/-- Exact optimum from a *single* call to a homogeneous matrix solver,
conditional on the specified generic contracts. No oracle for the original
rooted cut LP is assumed. The actual solver's polynomial-time theorem can
be composed after implementing this encoder in its machine model. -/
theorem solve_root (g : Graph V E) (r : V) (c : E → ℚ) (π : V → ℚ)
    (k : ℕ) (hk : 1 ≤ k) (hc : ∀ e, RatBits k (c e)) (hp : ∀ v, RatBits k (π v))
    (hcn : ∀ e, 0 ≤ c e) (hpn : ∀ v, 0 ≤ π v)
    (answer : HomData → Bool × List ℚ) (solver : HomSolves answer)
    (small : SmallBasic (rootIntA g r c π) (rootIntB g r c π) (rootBound V E k))
    (cols : List (Option (Option (RootVar V E)))) (rows : List (Option (RootRow V E)))
    (hn : cols.Nodup) (hcol : ∀ j, j ∈ cols) (hr : rows.Nodup) (hrow : ∀ i, i ∈ rows) :
    ∃ q, answer (rootData g r c π k cols rows) = (true,cols.map q) ∧
      let p : Var V E → ℚ := fun j => decode q (.inl j)
      0 < q none ∧ Model.Feasible g r (xcoord p) (ycoord p) ∧
      ∀ x' y', Model.RealFeasible g r x' y' →
        (Model.lp c π (ycoord p) (xcoord p) : ℝ) ≤ realLP c π y' x' := by
  obtain ⟨hA,hb⟩ := root_integer_bits g r c π k hk hc hp
  have hint : ∃ z, IntValid (rootIntA g r c π) (rootIntB g r c π) z := by
    obtain ⟨z,hz⟩ := root_affine_exists g r c π hcn hpn
    exact ⟨z,(clear_iff (rootA g r c π) (rootB c π) z).2 hz⟩
  rcases solver cols rows (rootNormal g r c π k) hn hcol hr hrow with ⟨q,hq,hv⟩ | ⟨_,hno⟩
  · exact ⟨q,hq,root_decode_correct hv hcn hpn⟩
  · exact False.elim (hno (chart_exists small hA hb hint))

end PCTSP.CompactLPSolverV8
