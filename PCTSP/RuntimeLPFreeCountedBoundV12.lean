module

public import PCTSP.RuntimeLPFreeCountedV12
public import PCTSP.RuntimeStrongCountedBoundV12

@[expose] public section

namespace PCTSP.RuntimeLPFree.Counted
open Turing.MultiTapeTM
set_option maxHeartbeats 1500000

theorem fullCap_poly (C e K f A b : ℕ) :
    PolyBounded (fun z : ℕ × ℕ => z.1+z.2)
      (fun z => fullCap C e K f A b z.1 z.2) := by
  let size := fun z : ℕ × ℕ => z.1+z.2
  have hn : PolyBounded size Prod.fst := PolyBounded.self.mono (by intro z; exact Nat.le_add_right _ _)
  have hm : PolyBounded size Prod.snd := PolyBounded.self.mono (by intro z; exact Nat.le_add_left _ _)
  have hc (a : ℕ) : PolyBounded size (fun _ => a) := .const a
  have hr := (hc 2).mul hn
  have hPay := (hn.mul (((hc 2).mul hr).add (hc 4))).add (hc 2)
  have hRate := hr.mul (hPay.add (hc 4))
  have hCand := ((hRate.add ((hc 3).mul hr)).add (hc 5))
  have hAdv := (hPay.add (hn.mul (hPay.add (hc 3)))).add (hc 4)
  have hPerf := ((((hr.mul (hAdv.add (hc 1))).add ((hc 4).mul hr)).add hn).add hr).add (hc 4)
  have hStep := ((((hm.add hn).mul (hCand.add (hc 2))).add
    ((hm.add hn).mul (((hc 2).mul (hm.add hn)).add (hc 2)))).add hPerf).add (hc 1)
  have hPrep := (((hc 2).mul ((hr.add (hc 1)).mul hStep)).add
    (hn.mul (((hc 6).mul hr).add (hc 4)))).add (hm.mul (((hc 2).mul hr).add (hc 2)))
  have hAsm := (hc 100).mul (((hn.add hm).add (hc 1)).pow 3)
  have hOpt := RuntimeStrong.runCap_poly C e K f
  have hFin := RuntimeFinal.finalCap_poly.add (hc 1)
  exact ((((((hPrep.add hr).add hAsm).add hOpt).add ((hc A).mul (hFin.pow b))).add ((hc A).mul hFin)).add (hc 4))

#print axioms fullCap_poly
end PCTSP.RuntimeLPFree.Counted
