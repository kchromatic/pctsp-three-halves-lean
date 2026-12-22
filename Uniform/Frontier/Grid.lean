module

public import Uniform.Frontier.Pivot

@[expose] public section


/-!
A common denominator for the *computed* pivots. The kernel direction
depends on the statistics matrix alone. Its polynomial output length
therefore bounds the increase in bit length independently of the weights.
-/
namespace WTAP.Frontier
open Cslib.LinearAlgebra Turing.MultiTapeTM

def OnGrid (D : ℕ) (w : List ℚ) : Prop :=
  ∀ q ∈ w, ∃ z : ℤ, (D : ℚ) * q = z

def bits (w : List ℚ) := (encList encRat w).length

def scale (w : List ℚ) := (w.map Rat.den).prod

theorem scale_spec (w : List ℚ) : 0 < scale w ∧ scale w ≤ 2 ^ bits w ∧ OnGrid (scale w) w := by
  induction w with
  | nil => simp [scale,bits,OnGrid]
  | cons q w ih =>
    have step : scale (q::w) = q.den * scale w := by simp [scale]
    have size : bits (q::w) = 2 * (encRat q).length + 1 + bits w := by
      simp only [bits,length_encList,List.map_cons,List.sum_cons]
    rw [step,size,pow_add]
    refine ⟨Nat.mul_pos q.den_pos ih.1,Nat.mul_le_mul ?_ ih.2.1,?_⟩
    · exact (den_lt_two_pow_length_encRat q).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · refine ⟨a.num * scale w,?_⟩
        push_cast
        rw [mul_right_comm,mul_comm (a.den : ℚ),Rat.mul_den_eq_num]
      · obtain ⟨z,hz⟩ := ih.2.2 a ha
        refine ⟨(q.den : ℤ)*z,?_⟩
        push_cast
        rw [mul_assoc,hz]

theorem OnGrid.entry {D : ℕ} {w : List ℚ} (h : OnGrid D w) (i : ℕ) :
    ∃ z : ℤ, (D : ℚ) * w.getD i 0 = z := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem w _ hi]
    exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default w _ (by omega)]
    exact ⟨0,by simp⟩

private theorem scale_sub {a b x y : ℚ} {D E : ℕ}
    (hx : 0 < x) (ha : ∃ z : ℤ, (D : ℚ) * a = z) (hb : ∃ z : ℤ, (D : ℚ) * b = z)
    (hy : ∃ z : ℤ, (E : ℚ) * y = z) :
    ∃ z : ℤ, ((D * (E * x.num.natAbs) : ℕ) : ℚ) * (a - b / x * y) = z := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k,hk⟩ := hy
  have num : (x.num.natAbs : ℚ) = x * x.den := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_pos.mpr hx).le,Rat.mul_den_eq_num]
  refine ⟨i * E * x.num - j * k * x.den,?_⟩
  push_cast
  rw [← hi,← hj,← hk,num,← Rat.mul_den_eq_num x]
  field_simp

def remaining (M : RatTable) (w : List ℚ) := (pivot (M,w)).map Prod.snd

theorem pivot_grid (M : RatTable) (wide : M.numRows < M.numCols)
    (constant : ∃ r, ∀ j, M.toMatrix r j = 1)
    (w : List ℚ) (hw : w.length = M.numCols) {D : ℕ} (hg : OnGrid D w) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2 ^ (2 * bits (direction M)) ∧ OnGrid (D*F) (remaining M w) := by
  obtain ⟨i,hi⟩ := positive_entry M wide constant
  have mem := (mem_ratios M w hw _).mpr ⟨i,hi,rfl⟩
  obtain ⟨j,hj,hq⟩ := (mem_ratios M w hw _).mp
    (limit_spec (M,w) (List.ne_nil_of_mem mem)).1
  have jmem : vec M j ∈ direction M := by
    unfold vec at *
    by_cases h : j.val < (direction M).length
    · rw [List.getD_eq_getElem _ _ h]
      exact List.getElem_mem _
    · rw [List.getD_eq_default _ _ (by omega)] at hj
      exact False.elim (lt_irrefl _ hj)
  have size := SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat)
    _ _ jmem
  have hnum : (vec M j).num.natAbs ≤ 2 ^ bits (direction M) :=
    (natAbs_num_lt_two_pow_length_encRat _).le.trans (Nat.pow_le_pow_right (by decide) size)
  obtain ⟨hp,hs,hh⟩ := scale_spec (direction M)
  refine ⟨scale (direction M) * (vec M j).num.natAbs,
    Nat.mul_pos hp (Int.natAbs_pos.mpr (Rat.num_pos.mpr hj).ne'),?_,?_⟩
  · rw [two_mul,pow_add]
    exact Nat.mul_le_mul hs hnum
  · intro a ha
    obtain ⟨⟨k,q⟩,hm,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hk,he,_⟩ := (positive_mem _ k q).mp hm
    have kn : k < M.numCols := by simpa only [shifted_length,hw] using hk
    have hval := congrFun (shifted_eq M w hw) ⟨k,kn⟩
    change (shifted (M,w)).getD k 0 =
      w.getD k 0 - limit (M,w) * (direction M).getD k 0 at hval
    change ∃ z : ℤ, _ * q = (z : ℚ)
    rw [← he,hval,← hq]
    exact scale_sub hj (hg.entry k) (hg.entry j.val) (hh.entry k)

/-- Allow the matrix and the surviving columns to change at every step.
B bounds the encoded matrix alone, excluding the weight vector. -/
inductive Chain (B : ℕ) (start : List ℚ) : ℕ → List ℚ → Prop where
  | initial : Chain B start 0 start
  | step {n w} (prev : Chain B start n w) (M : RatTable)
      (size : (RatTable.enc M).length ≤ B)
      (wide : M.numRows < M.numCols) (constant : ∃ r, ∀ j, M.toMatrix r j = 1)
      (dim : w.length = M.numCols) (pos : ∀ i, 0 < weights M w i) :
      Chain B start (n+1) (remaining M w)

/-- The number of successive pivots is bounded by the initial support size. -/
theorem Chain.length {B n : ℕ} {u w : List ℚ} (h : Chain B u n w) :
    w.length + n ≤ u.length := by
  induction h with
  | initial => simp
  | @step n w prev M size wide constant dim pos ih =>
    have drop := (pivot_spec M wide constant w dim pos).1
    rw [remaining,List.length_map]
    omega

/-- A single polynomial works for all chains and all prefixes of a chain.
Only an additive number of bits is lost per pivot, independently of the
sizes of the individual intermediate weights. -/
theorem grid_bound : ∃ c d : ℕ, ∀ {B n : ℕ} {u w : List ℚ}, Chain B u n w →
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (bits u + n * (c * (B+1)^d)) ∧ OnGrid D w := by
  obtain ⟨c,d,hc⟩ := direction_time.polyBounded_length.exists_le
  refine ⟨2*c,d,?_⟩
  intro B n u w h
  induction h with
  | initial =>
    obtain ⟨hp,hs,hh⟩ := scale_spec u
    exact ⟨scale u,hp,by simpa using hs,hh⟩
  | @step n w prev M size wide constant dim pos ih =>
    obtain ⟨D,hp,hs,hg⟩ := ih
    obtain ⟨F,fp,fs,gg⟩ := pivot_grid M wide constant w dim hg
    refine ⟨D*F,Nat.mul_pos hp fp,?_,gg⟩
    have le : bits (direction M) ≤ c * (B+1)^d :=
      (hc M).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ size) _))
    rw [Nat.succ_mul,← Nat.add_assoc,pow_add]
    refine Nat.mul_le_mul hs (fs.trans (Nat.pow_le_pow_right (by decide) ?_))
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ le

#print axioms grid_bound
#print axioms Chain.length

/-! ## Preservation of mass and the storage bound for a full list -/

theorem dense (M : RatTable) (w : List ℚ) (hw : w.length = M.numCols) :
    List.ofFn (weights M w) = w := by
  apply List.ext_getElem
  · rw [List.length_ofFn,hw]
  · intro i _ hi
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem w _ hi

theorem positive_eq (w : List ℚ) :
    (positive w).map Prod.snd = w.filter (fun q => decide (0 < q)) := by
  have eq : (List.range w.length).map (fun i => w.getD i 0) = w := by
    apply List.ext_getElem
    · simp
    · intro i _ hi
      rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ hi]
  have h := List.filter_map (l := List.range w.length) (f := fun i => w.getD i 0)
    (p := fun q => decide (0 < q))
  rw [eq] at h
  rw [h,positive,List.filter_map,List.map_map]
  rfl

private theorem sum_positive (w : List ℚ) (hn : ∀ q ∈ w, 0 ≤ q) :
    (w.filter fun q => decide (0 < q)).sum = w.sum := by
  induction w with
  | nil => simp
  | cons q w ih =>
    have hq := hn q (by simp)
    have ht := ih (fun x hx => hn x (by simp [hx]))
    rcases hq.eq_or_lt with h|h
    · subst q; simp [ht]
    · simp [h,ht]

theorem totals (M : RatTable) (wide : M.numRows < M.numCols)
    (constant : ∃ r, ∀ j, M.toMatrix r j = 1)
    (w : List ℚ) (hw : w.length = M.numCols) (pos : ∀ i, 0 < weights M w i) :
    (remaining M w).sum = w.sum := by
  obtain ⟨hn,_,hp⟩ := shifted_spec M wide constant w hw pos
  have size : (shifted (M,w)).length = M.numCols := (shifted_length _).trans hw
  have hsum (x : List ℚ) (hx : x.length = M.numCols) :
      ∑ i, weights M x i = x.sum := by rw [← List.sum_ofFn,dense M x hx]
  have hnon : ∀ q ∈ shifted (M,w), 0 ≤ q := by
    intro q hq
    rw [← dense M _ size,List.mem_ofFn] at hq
    obtain ⟨i,rfl⟩ := hq
    exact hn i
  obtain ⟨r,hr⟩ := constant
  rw [remaining,pivot,positive_eq,sum_positive _ hnon,← hsum _ size,← hsum _ hw]
  simpa only [Matrix.mulVec,dotProduct,hr,one_mul] using congrFun hp r

def Prob (w : List ℚ) := w.sum = 1 ∧ ∀ q ∈ w, 0 ≤ q

theorem Chain.prob {B n : ℕ} {u w : List ℚ} (h : Chain B u n w) (hu : Prob u) : Prob w := by
  induction h with
  | initial => exact hu
  | @step n w prev M size wide constant dim pos ih =>
    refine ⟨(totals M wide constant w dim pos).trans ih.1,?_⟩
    rw [remaining,pivot,positive_eq]
    exact fun _ hq => (of_decide_eq_true (List.mem_filter.mp hq).2).le

theorem bits_bound {D s : ℕ} {w : List ℚ} (hw : Prob w)
    (hp : 0 < D) (hs : D ≤ 2 ^ s) (hg : OnGrid D w) :
    bits w ≤ w.length * (2 * (3*(s+1)+3) + 1) := by
  apply length_encList_le
  intro q hq
  have nonneg := hw.2 q hq
  have le : q ≤ 1 := (List.single_le_sum hw.2 q hq).trans_eq hw.1
  obtain ⟨z,hz⟩ := hg q hq
  have hd : q.den ∣ D := by
    have eq : Rat.divInt z (D : ℤ) = q := by
      rw [Rat.divInt_eq_div,Int.cast_natCast,← hz,mul_comm]
      exact mul_div_cancel_right₀ _ (by positivity)
    have h := Rat.den_dvd z D
    rw [eq] at h
    exact_mod_cast h
  have hn : q.num.natAbs ≤ q.den := by
    have h : (q.num.natAbs : ℚ) ≤ q.den := by
      rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr nonneg),← Rat.mul_den_eq_num]
      exact mul_le_of_le_one_left (by positivity) le
    exact_mod_cast h
  have hsize : D.size ≤ s + 1 := Nat.size_le.mpr (by rw [pow_succ]; omega)
  have hc := length_encRat_le q (hn.trans (Nat.le_of_dvd hp hd)) (Nat.le_of_dvd hp hd)
  omega

theorem storage_bound : ∃ c d : ℕ, ∀ {B n : ℕ} {u w : List ℚ}, Prob u → Chain B u n w →
    bits w ≤ u.length * (2 * (3*(bits u + u.length * (c * (B+1)^d) + 1)+3) + 1) := by
  obtain ⟨c,d,hc⟩ := grid_bound
  refine ⟨c,d,?_⟩
  intro B n u w hu h
  obtain ⟨D,hp,hs,hg⟩ := hc h
  have drop := h.length
  have grow := Nat.mul_le_mul_right (c * (B+1)^d) (show n ≤ u.length by omega)
  exact (bits_bound (h.prob hu) hp hs hg).trans (Nat.mul_le_mul (by omega) (by omega))

#print axioms storage_bound
end WTAP.Frontier
