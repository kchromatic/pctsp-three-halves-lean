module

public import PCTSP.RoutingTapeV13

@[expose] public section

/-! The first minimum, including the default as the last candidate. -/
namespace PCTSP.RoutingReduction.Tape
open Model Ordered RuntimeOrdered
open RuntimeSubtour (packMatrix distRaw distRaw_time distRaw_pack)
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {N k h w : ℕ} {d : Fin N → Fin N → ℚ} {π : Fin N → ℚ} {s : Fin N}
variable {ps qs rs : List (Fin N × Fin N)} {xs : Blocks (Fin N)} {D A : Finset (Fin N)}
variable {S : Solver (Fin N)} {F : Family (Fin N)} {G : GraphAlgo} {R : Root (Fin N)}

def select (q : Q) (a : Bs) (xs : List Bs) :=
  let v := (xs.map (price q)).foldl min (price q a)
  (xs.filter fun x => decide (price q x = v)).headD a

theorem select_time :
    ComputableInPolyTime (fun z : (Q × Bs) × List Bs => select z.1.1 z.1.2 z.2)
      (encProd (encProd encQ encB) (encList encB)) encB := by
  let z := id' (encIn := encProd (encProd encQ encB) (encList encB))
  let p := z.fst'.fst'
  let t := price_time.comp ((p.comp (fst _ encB)).prod (snd _ _))
  let v := rat_listMinD.comp ((price_time.comp z.fst').prod (mapWithInput (f := fun (z : (Q × Bs) × List Bs) b => price z.1.1 b) z.snd' t))
  exact listHeadDWithInput (filterWithInput (test := fun (x : (Q × Bs) × List Bs) b => decide (price x.1.1 b = ((x.2.map (price x.1.1)).foldl min (price x.1.1 x.1.2)))) z.snd' (rat_eq' t (v.comp (fst _ _)))) z.fst'.snd'

theorem fold_min (a b : ℚ) (xs : List ℚ) :
    xs.foldl min (min a b) = min b (xs.foldl min a) := by
  induction xs generalizing a with
  | nil => exact min_comm _ _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [min_right_comm]
    exact ih _

theorem minimum_price (hd : Split.Metric d) (a : Answer ps) (xs : List (Answer ps)) :
    ((xs.map out).map (price (pack d π ps))).foldl min (price (pack d π ps) (out a)) =
      score d π (best d π a xs) := by
  induction xs with
  | nil => exact price_exact hd a
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.foldl_cons,fold_min,ih,price_exact hd]
    exact (cheaper_score _ _).symm

theorem select_exact (hd : Split.Metric d) (a : Answer ps) (xs : List (Answer ps)) :
    select (pack d π ps) (out a) (xs.map out) = out (best d π a xs) := by
  unfold select
  rw [minimum_price hd]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [best,List.foldr_cons,cheaper,List.map_cons,List.filter_cons,price_exact hd] at ih ⊢
    by_cases h : score d π x ≤ score d π (best d π a xs)
    · simp [best] at h
      simp [h]
    · have h' := ne_of_gt (lt_of_not_ge h)
      simp only [best] at h h'
      simp only [ite_eq_right h,h',decide_false,Bool.false_eq_true,ite_false]
      exact ih

theorem out_compact (a : Answer ps) : out (compact a) = (out a).map List.dedup := by
  simp [out,compact,blocks,List.map_map,Function.comp_def,
    List.dedup_map_of_injective (Fin.val_injective (n := N))]

def writeRow (b : Bs) := b.map List.dedup
theorem writeRow_time : ComputableInPolyTime writeRow encB encB :=
  map (dedup (id' (encIn := citiesEnc)))

theorem out_len (a : Answer ps) : (out a).length = ps.length := by
  simp [out,blocks,blocks_length a.tracks]

end PCTSP.RoutingReduction.Tape
