module

public import PCTSP.RuntimePreprocessV9
public import PCTSP.RuntimeGrowthTapeV9
public import PCTSP.RuntimeSupplementV9

@[expose] public section

namespace PCTSP.RuntimePreprocess
open Turing.MultiTapeTM
/-- Full native graph-to-interpolation preprocessing, with both sparse
growth passes and all threshold scans, in polynomial multitape time. -/
theorem preprocess_time : ComputableInPolyTime preprocess inputEnc outputEnc :=
  preprocessWith_time RuntimeGrowthTape.full_time RuntimeSupplement.supplement_time RuntimeGrowthTape.load_time

#print axioms preprocess_time
end PCTSP.RuntimePreprocess
