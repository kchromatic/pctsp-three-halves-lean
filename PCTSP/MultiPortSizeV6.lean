module

public import PCTSP.MultiPortV6
public import PCTSP.Quota

@[expose] public section

/-! Exact sizes of the quota gadget, and clamping thresholds on the
unit box. These are size bounds, not an implementation of the
subroutine used to solve the ordinary join problem. -/
namespace PCTSP.MultiPortV6
open Finset
variable {V E : Type} [Fintype V] [Fintype E]
    {g : Graph V E} {p : V → ℕ}

omit [Fintype E] in
theorem vertex_card : Fintype.card (Vertex p) = ∑ v, (p v + 1) := by
  simp [Vertex]

theorem edge_card : Fintype.card (Edge g p) =
    (∑ e, p (g.a e) * p (g.b e)) + ∑ v, p v := by
  simp [Edge,Ext,Spoke]

omit [Fintype E] in
theorem vertex_card_bound {N : ℕ} (h : ∀ v, p v ≤ N) :
    Fintype.card (Vertex p) ≤ Fintype.card V * (N + 1) := by
  rw [vertex_card]
  calc
    _ ≤ ∑ _v : V, (N + 1) := sum_le_sum fun v _ => Nat.add_le_add_right (h v) 1
    _ = _ := by simp

theorem edge_card_bound {N : ℕ} (h : ∀ v, p v ≤ N) :
    Fintype.card (Edge g p) ≤ Fintype.card E * N^2 + Fintype.card V * N := by
  rw [edge_card]
  calc
    _ ≤ (∑ _e : E, N^2) + ∑ _v : V, N :=
      Nat.add_le_add (sum_le_sum fun e _ => by rw [pow_two]; exact Nat.mul_le_mul (h _) (h _))
        (sum_le_sum fun v _ => h v)
    _ = _ := by simp

end PCTSP.MultiPortV6

namespace PCTSP.Quota
open Finset Model
variable {V E : Type} [DecidableEq V] [Fintype E]

/-- At most max(1,|E|) free passages need be represented. -/
def clamp (E : Type) [Fintype E] (h : ℕ) : ℕ :=
  min h (max 1 (Fintype.card E))

omit [DecidableEq V] in
theorem clamp_mono {a b : ℕ} (h : a ≤ b) : clamp E a ≤ clamp E b := by
  unfold clamp
  exact min_le_min_right _ h

omit [DecidableEq V] in
theorem clamp_positive {a : ℕ} (h : 0 < a) : 0 < clamp E a := by
  unfold clamp
  omega

variable {g : Graph V E} {z l : E → ℚ} {w : Finset V → ℚ} {U : Finset (Finset V)}

theorem mass_unitbox (hz : ∀ e, z e ≤ 1) (C : Finset V) :
    mass z (g.cut C) ≤ Fintype.card E := by
  unfold mass
  calc
    _ ≤ ∑ _e ∈ g.cut C, (1 : ℚ) := sum_le_sum fun e _ => hz e
    _ = ((g.cut C).card : ℚ) := by simp
    _ ≤ _ := by exact_mod_cast card_le_univ (g.cut C)

theorem toll_clamp (hz : ∀ e, z e ≤ 1) (C : Finset V) (h : ℕ) :
    max (mass z (g.cut C) - 2 * (clamp E h : ℚ)) 0 =
      max (mass z (g.cut C) - 2 * (h : ℚ)) 0 := by
  rcases le_total h (max 1 (Fintype.card E)) with hle | hge
  · simp [clamp,min_eq_left hle]
  have hb : (Fintype.card E : ℚ) ≤ max 1 (Fintype.card E : ℚ) := le_max_right _ _
  have hnn : 0 ≤ max 1 (Fintype.card E : ℚ) := le_trans (by norm_num) (le_max_left _ _)
  have hh : (max 1 (Fintype.card E) : ℚ) ≤ h := by exact_mod_cast hge
  have hm := mass_unitbox hz C (g := g)
  have hc : (clamp E h : ℚ) = (max 1 (Fintype.card E) : ℚ) := by
    rw [clamp,min_eq_right hge]
    push_cast
    rfl
  rw [hc,max_eq_right (by linarith),max_eq_right (by linarith)]

theorem energy_clamp (hz : ∀ e, z e ≤ 1) (h : Finset V → ℕ) :
    energy g l U w (fun C => 2 * (clamp E (h C) : ℚ)) z =
      energy g l U w (fun C => 2 * (h C : ℚ)) z := by
  unfold energy
  simp_rw [toll_clamp hz]

end PCTSP.Quota
