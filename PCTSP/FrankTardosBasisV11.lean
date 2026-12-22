module

public import PCTSP.FrankTardosApproxV11
public import CslibFrontier.Algorithms.LatticeReduction.LLL

@[expose] public section

/-! Native small simultaneous approximation using the certified CSLib LLL.
The lattice entries use only polynomially many bits in d and N: the
original integer residual is rounded to a fixed-size dyadic-style grid. -/
namespace PCTSP.FrankTardos
open Finset Matrix Cslib.Algorithms.LatticeReduction Cslib.LinearAlgebra
set_option maxHeartbeats 1500000

/-- The first coordinate stores q, and the rest store q*t - D*p. -/
def embed {d : ℕ} (L : ℤ) (t : ZVec d) (q : ℤ) (p : ZVec d) : ZVec (d+1) :=
  Fin.cons q fun i => q*t i-L*p i

def basis {d : ℕ} (L : ℤ) (t : ZVec d) : Matrix (Fin (d+1)) (Fin (d+1)) ℤ :=
  Fin.cons (Fin.cons 1 t) (fun i => Fin.cons 0 fun j => if i = j then L else 0)

@[simp] theorem embed_zero {d : ℕ} (L : ℤ) (t : ZVec d) (q : ℤ) (p : ZVec d) : embed L t q p 0 = q := rfl
@[simp] theorem embed_succ {d : ℕ} (L : ℤ) (t : ZVec d) (q : ℤ) (p : ZVec d) (i : Fin d) : embed L t q p i.succ = q*t i-L*p i := rfl

@[simp] theorem basis_zero_zero {d : ℕ} (L : ℤ) (t : ZVec d) : basis L t 0 0 = 1 := rfl
@[simp] theorem basis_zero_succ {d : ℕ} (L : ℤ) (t : ZVec d) (j : Fin d) : basis L t 0 j.succ = t j := rfl
@[simp] theorem basis_succ_zero {d : ℕ} (L : ℤ) (t : ZVec d) (i : Fin d) : basis L t i.succ 0 = 0 := rfl
@[simp] theorem basis_succ_succ {d : ℕ} (L : ℤ) (t : ZVec d) (i j : Fin d) : basis L t i.succ j.succ = if i=j then L else 0 := rfl

theorem basis_det {d : ℕ} (L : ℤ) (t : ZVec d) : (basis L t).det = L^d := by
  have h : (basis L t).IsUpperTriangular := by
    intro i j hj
    revert hj
    refine Fin.cases ?_ (fun i' => ?_) i <;> intro hj
    · change j < (0:Fin (d+1)) at hj
      exact False.elim (Fin.not_lt_zero _ hj)
    · revert hj
      refine Fin.cases ?_ (fun j' => ?_) j <;> intro hj
      · simp
      · change j'.succ < i'.succ at hj
        have hne : i' ≠ j' := by intro h; subst j'; exact lt_irrefl _ hj
        simp [hne]
  rw [Matrix.det_of_isUpperTriangular h,Fin.prod_univ_succ]
  simp

theorem embed_sum_basis {d : ℕ} (L : ℤ) (t : ZVec d) (q : ℤ) (p : ZVec d) :
    ∑ i : Fin (d+1), (Fin.cons (α := fun _ => ℤ) q (-p) i) • (basis L t i : ZVec (d+1)) = embed L t q p := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Fin.sum_univ_succ,Pi.smul_apply]
  · simp [Fin.sum_univ_succ,sub_eq_add_neg,mul_comm]

theorem embed_mem_span {d : ℕ} (L : ℤ) (t : ZVec d) (q : ℤ) (p : ZVec d) :
    intToEuclidean (embed L t q p) ∈ Submodule.span ℤ (Set.range fun i => intToEuclidean (basis L t i)) := by
  refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨Fin.cons q (-p),?_⟩
  simpa only [map_sum,map_zsmul] using congrArg (intToEuclidean (m := d+1)) (embed_sum_basis L t q p)

theorem mem_span_embed {d : ℕ} {L : ℤ} {t : ZVec d} {x : ZVec (d+1)}
    (hx : intToEuclidean x ∈ Submodule.span ℤ (Set.range fun i => intToEuclidean (basis L t i))) :
    ∃ (q : ℤ) (p : ZVec d), x = embed L t q p := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
  let q := a 0
  let p : ZVec d := fun i => -(a i.succ)
  have he : a = Fin.cons q (-p) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [q,p]
  rw [he] at ha
  refine ⟨q,p,intToEuclidean_injective ?_⟩
  exact ha.symm.trans (by simpa only [map_sum,map_zsmul] using congrArg (intToEuclidean (m := d+1)) (embed_sum_basis L t q p))

theorem sq_bound {d N : ℕ} (hN : 0 < N) (t : ZVec d) :
    ∃ x : ZVec (d+1), x ≠ 0 ∧
      intToEuclidean x ∈ Submodule.span ℤ (Set.range fun i => intToEuclidean (basis (D d N) t i)) ∧
      dotProduct x x ≤ ((d+1:ℕ):ℤ)*(K d N:ℤ)^2 := by
  obtain ⟨q,p,hq,hK,hs⟩ := grid_short hN t
  let x := embed (D d N) t q p
  have hcoord (i : Fin (d+1)) : (x i).natAbs ≤ K d N := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [x] using hK
    · simpa [x] using (hs i).le
  refine ⟨x,?_ ,embed_mem_span _ _ _ _,?_⟩
  · intro hx
    apply hq
    have he := congrFun hx 0
    simpa [x] using he
  · unfold dotProduct
    calc
      _ ≤ ∑ _ : Fin (d+1), (K d N:ℤ)^2 := sum_le_sum fun i _ => by
        have hu := hcoord i
        have hu' : |x i| ≤ (K d N:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hu
        have hsq := pow_le_pow_left₀ (abs_nonneg (x i)) hu' 2
        simpa [sq_abs,pow_two] using hsq
      _ = _ := by simp

theorem reduced_short {d N : ℕ} (hN : 0 < N) (t : ZVec d)
    (M' : Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (hspan : Submodule.span ℤ (Set.range fun i => intToEuclidean (M' i)) =
      Submodule.span ℤ (Set.range fun i => intToEuclidean (basis (D d N:ℤ) t i)))
    (hred : IsReduced (3/4) (fun i => intToEuclidean (M' i)))
    (hli : LinearIndependent ℝ (fun i => intToEuclidean (M' i))) :
    M' 0 ≠ 0 ∧ (∀ i, (M' 0 i).natAbs ≤ Q d N) ∧
      ∃ q p, M' 0 = embed (D d N:ℤ) t q p := by
  let x := M' 0
  have he : x = M' 0 := rfl
  have hx0 : x ≠ 0 := by
    intro h
    have hne := hli.ne_zero (0:Fin (d+1))
    apply hne
    change intToEuclidean (M' 0) = 0
    rw [← he,h,map_zero]
  have hmem : intToEuclidean x ∈ Submodule.span ℤ (Set.range fun i => intToEuclidean (basis (D d N:ℤ) t i)) := by
    rw [← hspan,he]
    exact Submodule.subset_span ⟨0,rfl⟩
  obtain ⟨y,hy0,hym,hylen⟩ := sq_bound hN t
  have hym' : intToEuclidean y ∈ Submodule.span ℤ (Set.range fun i => intToEuclidean (M' i)) := by
    rw [hspan]
    exact hym
  have h := hred.norm_sq_le (by norm_num) (by norm_num) hym'
    ((map_ne_zero_iff _ intToEuclidean_injective).mpr hy0)
  have h' : (dotProduct x x:ℤ) ≤ 2^d * dotProduct y y := by
    rw [← he,norm_sq_intToEuclidean,norm_sq_intToEuclidean] at h
    norm_num at h
    exact_mod_cast h
  have hpow : d+1 ≤ 2^d := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hpow' : ((d+1:ℕ):ℤ) ≤ 2^d := by exact_mod_cast hpow
  have hsq : dotProduct x x ≤ (Q d N:ℤ)^2 := by
    calc
      _ ≤ 2^d * dotProduct y y := h'
      _ ≤ 2^d * (((d+1:ℕ):ℤ)*(K d N:ℤ)^2) := mul_le_mul_of_nonneg_left hylen (by positivity)
      _ ≤ 2^d * ((2:ℤ)^d*(K d N:ℤ)^2) := by gcongr
      _ = _ := by simp only [Q,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; ring
  refine ⟨hx0,fun i => ?_,mem_span_embed hmem⟩
  have hxi : x i*x i ≤ dotProduct x x := by
    exact single_le_sum (f := fun j => x j*x j) (fun j _ => mul_self_nonneg (x j)) (mem_univ i)
  have hsmall : |x i| ≤ (Q d N:ℤ) := by
    have hs : |x i|^2 ≤ (Q d N:ℤ)^2 := by simpa [sq_abs,pow_two] using hxi.trans hsq
    nlinarith only [abs_nonneg (x i),show 0 ≤ (Q d N:ℤ) by positivity,hs]
  rw [← Int.natCast_natAbs] at hsmall
  exact_mod_cast hsmall


#print axioms reduced_short
end PCTSP.FrankTardos
