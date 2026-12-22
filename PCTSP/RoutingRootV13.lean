module

public import Mathlib.Data.List.GetD
public import PCTSP.RoutingImproveV13
public import PCTSP.RuntimeMetricMatrixV11
public import PCTSP.RuntimeProjectedMainV13

@[expose] public section

/-! Interface from the actual output of the projected vertex solver to
the rooted tour subroutine, including all matrix and penalty conversions. -/
namespace PCTSP.RoutingReduction
open Finset Model Ordered
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]
variable {d : V → V → ℚ} {s t : V} {W : Finset V} {n : V × V → ℕ}
variable {ps qs rs : List (V × V)} {Y : Finset V} {v : V × V → ℕ}
variable {π : V → ℚ} {ρ δ : ℚ}
variable {j u m : V × V → ℕ} {a b x y : V} {e : V × V} {A X : Finset V}
variable {I B : Finset V} {h k : ℕ} {β : ℚ} {cities : List V}

open RuntimeSubtour RuntimeMetricTour
open Turing.MultiTapeTM ComputableInPolyTime

theorem walk_simple (hd : Split.Metric d) (w : Walk (pairs V) s s W n) :
    ∃ m, Simple s [] W m ∧ travel d m ≤ travel d n := by
  apply simplify hd (by simp : [s].Nodup)
  apply exact_reduction.mp
  obtain ⟨xs,hx,rfl⟩ := trace w
  exact ⟨xs,hx,List.nil_sublist _,rfl⟩

abbrev GraphAlgo := RuntimeInputV9.Input → RuntimePipeline.Output

def Certified (A : GraphAlgo) (ρ : ℚ) :=
  ∀ p (h : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p h) →
    RuntimePipeline.Correct p h (A p) ρ

variable {N : ℕ} {G : GraphAlgo}

def Realizes (G : GraphAlgo) (D : MatrixTape) (R : Root (Fin N)) :=
  ∀ π, (∀ x, 0 ≤ π x) → ∀ s, let ys := (R π s).rest;
    runMatrix G (D,s.val,(List.finRange N).map π) = (true,(s::ys).map Fin.val) ∧
    Trace (pairs _) s s (s::ys) (R π s).used ∧ (s::ys).toFinset = (R π s).sites

theorem matrix_root (D : MatrixTape) (hD : D.length = N)
    (d : Fin N → Fin N → ℚ) (hd : Split.Metric d)
    (he : ∀ a b : Fin N, distRaw D a.val b.val = d a b)
    (hG : Certified G ρ) (hr : 0 ≤ ρ) :
    ∃ R : Root (Fin N), Realizes G D R ∧ RootCorrect d ρ R := by
  subst N
  have aux (π : Fin D.length → ℚ) (s : Fin D.length) :
      ∃ l : Loop s, (∀ x, 0 ≤ π x) →
        (let ys := l.rest;
          runMatrix G (D,s.val,(List.finRange D.length).map π) = (true,(s::ys).map Fin.val) ∧
          Trace (pairs _) s s (s::ys) l.used ∧ (s::ys).toFinset = l.sites) ∧
        ∀ W n, Walk (pairs _) s s W n →
          travel d l.used + fee π l.sites ≤ ρ * (travel d n + fee π W) := by
    by_cases hn : ∀ x, 0 ≤ π x
    · let P : MetricInput := (D,s.val,(List.finRange D.length).map π)
      have hd' : RuntimeMetricTour.dist P = d := funext fun a => funext (he a)
      have hp : validMatrix P := by
        refine ⟨s.isLt,by simp [P],?_,hd'.symm ▸ hd⟩
        intro q hq
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp hq
        exact hn _
      have hπ : (fun a : Fin D.length => P.2.2.getD a.val 0) = π := by
        funext a
        simp only [P]
        rw [List.getD_eq_getElem _ _ (by simp),List.getElem_map]
        simp
      obtain ⟨W,ys,m,hout,ht,hnd,hsite,hcost⟩ := matrix_shortcut_spec (A := G) P hp
        (hG _ _ (graphInput_pairMetric P hp).connected)
      refine ⟨⟨W,m,ys,ht,hsite,hnd⟩,fun _ => ⟨⟨hout,ht,hsite⟩,?_⟩⟩
      intro U j hw
      obtain ⟨k,hk,hv⟩ := walk_simple hd hw
      have hh := hcost U k hk
      rw [hd',hπ] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (value_le_of_travel hv π U) hr)
    · exact ⟨⟨{s},0,[],(Trace.nil s).pause,by simp,by simp⟩,fun h => False.elim (hn h)⟩
  choose R hR using aux
  exact ⟨R,fun π h s => (hR π s h).1,fun π h s => (hR π s h).2⟩

theorem vertex_root (d : Fin N → Fin N → ℚ) (hd : Split.Metric d)
    (hG : Certified G ρ) (hr : 0 ≤ ρ) :
    ∃ R : Root (Fin N), Realizes G (packMatrix d) R ∧ RootCorrect d ρ R :=
  matrix_root _ (packMatrix_length d) d hd (distRaw_pack d) hG hr


theorem Good.prescribed {F : Family V} (h : Good d β F)
    (hn : ∀ x, 0 ≤ π x) (ps : List (V × V)) (hl : ps.length ≤ k) :
    Bound d π β (Paths (pairs V) ps) :=
  ⟨_,_,(F k π ps).ok,fun _ _ hp => h k π hn hp hl⟩

theorem Good.ordered {F : Family V} (h : Good d β F) (hd : Split.Metric d)
    (hn : ∀ x, 0 ≤ π x) (hb : 0 ≤ β) {req : List V} (hreq : (s::req).Nodup)
    (hl : (s::req).length ≤ k) :
    Bound d π β (Simple s req) :=
  Ordered.of_paths hd hreq hb hl (fun ps => h.prescribed hn ps)

variable {ε : ℚ} {r : RuntimeSubtour.Rounder}

/-- Direct composition with the strict PCTSP solver. The recovered root
tours agree with the output of the timed graph algorithm. -/
theorem strict_routing (he : 0 < ε) (hu : ε ≤ 1/2)
    (hr : RuntimeSubtour.GivenOptimalCorrect ε r)
    (ht : ComputableInPolyTime r RuntimeSubtour.givenInputEnc RuntimeMetricOutput.cityEnc) :
    ∃ G : GraphAlgo, ComputableInPolyTime G RuntimeLPFree.inputEnc RuntimeLPFree.outputEnc ∧
      Certified G (3/2-ε^3/16) ∧
      ∀ N (d : Fin N → Fin N → ℚ), Split.Metric d →
        ∃ R : Root (Fin N), Realizes G (packMatrix d) R ∧
          Good d (3/2-ε^3/24) (multipath (List.finRange N) d (ε^3/48) R) := by
  obtain ⟨K,hK,hG⟩ := RuntimeProjected.strict_transfer he hu hr ht
  have hp := pow_le_pow_left₀ he.le hu 3
  have h1 : 1 ≤ 3/2-ε^3/16 := by linarith
  have h2 : 3/2-ε^3/16 ≤ 3/2 := by linarith [pow_pos he 3]
  refine ⟨RuntimeProjected.strict K ε r,hK,hG,fun N d hd => ?_⟩
  obtain ⟨R,hR,hok⟩ := vertex_root d hd (G := RuntimeProjected.strict K ε r)
    (ρ := 3/2-ε^3/16) hG (by linarith)
  refine ⟨R,hR,?_⟩
  rw [← TwoBudgets.routing_loss]
  exact multipath_bound (by simp) hd hok h1 h2 (by positivity) (by linarith)

theorem strict_ordered (he : 0 < ε) (hu : ε ≤ 1/2)
    (hr : RuntimeSubtour.GivenOptimalCorrect ε r)
    (ht : ComputableInPolyTime r RuntimeSubtour.givenInputEnc RuntimeMetricOutput.cityEnc)
    {d : Fin N → Fin N → ℚ} (hd : Split.Metric d)
    {π : Fin N → ℚ} (hn : ∀ x, 0 ≤ π x)
    {s : Fin N} {req : List (Fin N)} (hreq : (s::req).Nodup) (hl : (s::req).length ≤ k) :
    Bound d π (3/2-ε^3/24) (Simple s req) := by
  obtain ⟨_,_,_,hc⟩ := strict_routing he hu hr ht
  obtain ⟨_,_,h⟩ := hc N d hd
  exact h.ordered hd hn (by linarith [pow_le_pow_left₀ he.le hu 3]) hreq hl

end PCTSP.RoutingReduction
