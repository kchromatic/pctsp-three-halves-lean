module

public import PCTSP.RuntimeStrongCountedSolverV12

@[expose] public section

namespace PCTSP.RuntimeStrong
open Turing.MultiTapeTM FrankTardos
set_option maxHeartbeats 1500000

/-- The displayed combinatorial operation cap is literally polynomial
in the aggregate graph size. Constants are chosen once per machine. -/
theorem runCap_poly (C e K f : ℕ) :
    PolyBounded (fun z : ℕ × ℕ => z.1+z.2)
      (fun z => runCap C e K f z.1 z.2 (2*z.1)) := by
  let size := fun z : ℕ × ℕ => z.1+z.2
  have hn : PolyBounded size Prod.fst := PolyBounded.self.mono (by intro z; exact Nat.le_add_right _ _)
  have hm : PolyBounded size Prod.snd := PolyBounded.self.mono (by intro z; exact Nat.le_add_left _ _)
  have hc (a : ℕ) : PolyBounded size (fun _ => a) := .const a
  have hs := (hc 2).mul hn
  have hd := hm.add hs
  have hN := (hd.mul (hm.add (hc 1))).add (hc 1)
  have hW := (hd.add (hc 1)).mul (((hc 2).add hN).add hd)
  have hI := (((hc 2).mul (hN.add (hc 1))).add
    (hd.mul (((hc 2).mul (hW.add (hc 2))).add (hc 1)))).add (hc 1)
  have hS := ((((hc 21).mul (hd.add (hc 1))).add
    (hd.mul (((hc 8).mul (hW.add (hc 2))).add (hc 6)))).add
    ((hc C).mul ((hI.add (hc 1)).pow e))).add ((hc C).mul (hI.add (hc 1)))
  have hR := (((hd.mul hS).add ((hc 5).mul hd)).add (hc 2)).add ((hc 4).mul (hd.add (hc 1)))
  have hw := (((hc 4).mul (hd.pow 3)).add ((hN.mul hd).mul (hd.add (hc 2)))).add (hc 1)
  have hB := ((((((hc 16).mul hn).add ((hc 12).mul hm)).add
    ((((hc 4).mul hm).add ((hc 2).mul hs)).mul
      (((hc 2).mul (((hc 3).mul hw).add (hc 6))).add (hc 1)))).add
    (((hc 2).mul hm).mul (((hc 2).mul (((hc 6).mul hn).add (hc 3))).add (hc 1)))).add
    (hs.mul (((hc 6).mul hn).add (hc 1)))).add (hc 12)
  have hSol := ((hc K).mul ((hB.add (hc 1)).pow f)).add ((hc K).mul (hB.add (hc 1)))
  exact (hR.add hSol).add (hc 3)

#print axioms runCap_poly
end PCTSP.RuntimeStrong
