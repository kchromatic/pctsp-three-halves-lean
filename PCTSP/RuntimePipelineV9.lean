module

public import PCTSP.RuntimePreprocessV9
public import PCTSP.RuntimeInterpolationV9
public import PCTSP.RuntimeFinalV9

@[expose] public section

namespace PCTSP.RuntimePipeline
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut

abbrev Output := Bool × RuntimeFinal.Output
abbrev outputEnc := encProd encBool RuntimeFinal.outputEnc

def finalInput (p : RuntimePreprocess.PostData) (J : Mask) : RuntimeFinal.Input :=
  (p.1,(p.2.1,(p.2.2,J)))

theorem finalInput_time : ComputableInPolyTime (fun x : RuntimePreprocess.PostData × Mask =>
    finalInput x.1 x.2) (encProd RuntimePreprocess.postEnc maskEnc) RuntimeFinal.inputEnc :=
  (fst _ _).fst'.prod ((fst _ _).snd'.fst'.prod ((fst _ _).snd'.snd'.prod (snd _ _)))

def round (K : RuntimeJoinInput.KBound) (p : RuntimeDirection.Input) : RuntimeInterpolation.State :=
  RuntimeInterpolation.solve (RuntimeDirection.pick K) p

theorem round_time (K : RuntimeJoinInput.KBound) :
    ComputableInPolyTime (round K) RuntimeDirection.inputEnc RuntimeInterpolation.stateEnc :=
  RuntimeInterpolation.solve_time RuntimeDirection.auxEnc (RuntimeDirection.pick_time K)

def finish (K : RuntimeJoinInput.KBound) (p : RuntimePreprocess.Output) : Output :=
  let j := round K p.2.1
  (p.1 && j.2.1,RuntimeFinal.finish (finalInput p.2.2 j.2.2))

theorem finish_time (K : RuntimeJoinInput.KBound) :
    ComputableInPolyTime (finish K) RuntimePreprocess.outputEnc outputEnc := by
  let p := id' (encIn := RuntimePreprocess.outputEnc)
  have j := (round_time K).comp p.snd'.fst'
  exact (bool_and' p.fst' j.snd'.fst').prod
    (RuntimeFinal.finish_time.comp (finalInput_time.comp (p.snd'.snd'.prod j.snd'.snd')))

def runWith (K : RuntimeJoinInput.KBound) (pre : RuntimeInputV9.Input → RuntimePreprocess.Output)
    (p : RuntimeInputV9.Input) : Output := finish K (pre p)

theorem runWith_time (K : RuntimeJoinInput.KBound)
    {pre : RuntimeInputV9.Input → RuntimePreprocess.Output}
    (hpre : ComputableInPolyTime pre RuntimeInputV9.inputEnc RuntimePreprocess.outputEnc) :
    ComputableInPolyTime (runWith K pre) RuntimeInputV9.inputEnc outputEnc :=
  (finish_time K).comp hpre

def run (K : RuntimeJoinInput.KBound) : RuntimeInputV9.Input → Output :=
  runWith K RuntimePreprocess.preprocess

end PCTSP.RuntimePipeline
