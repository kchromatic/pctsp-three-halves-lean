module

public import PCTSP.RoutingListsV13

@[expose] public section

/-! Canonical lists for arbitrary masks of cities, including tied radii. -/
namespace PCTSP.RoutingReduction.Tape
open Model Ordered RuntimeOrdered
open RuntimeSubtour (packMatrix distRaw distRaw_time distRaw_pack)
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {N k h w : ℕ} {d : Fin N → Fin N → ℚ} {π : Fin N → ℚ} {s : Fin N}
variable {ps qs rs : List (Fin N × Fin N)} {xs : Blocks (Fin N)} {D A : Finset (Fin N)}
variable {S : Solver (Fin N)} {F : Family (Fin N)} {G : GraphAlgo} {R : Root (Fin N)}

def flag (A : Finset (Fin N)) := ((List.finRange N).filter (fun x => decide (x ∈ A))).map Fin.val
def minus (q : Q) (A : List ℕ) := (vertices q).filter fun x => !decide (x ∈ A)
def meet (q : Q) (A B : List ℕ) :=
  (vertices q).filter fun x => decide (x ∈ A) && decide (x ∈ B)
def layer (q : Q) (s t : ℕ) := (vertices q).filter fun x =>
  decide (distRaw q.2.1 s x < distRaw q.2.1 s t)
def prefixList (q : Q) (s : ℕ) := vertices q :: (vertices q).map (layer q s)
def zone (q : Q) (xs : List ℕ) (e : E) := (vertices q).filter fun x =>
  xs.any fun y => decide (distRaw q.2.1 x y ≤ distRaw q.2.1 e.1 e.2)
def masked (q : Q) (A : List ℕ) (es : Es) : Q :=
  (q.1,q.2.1,(vertices q).map (fun x => if x ∈ A then q.2.2.1.getD x 0 else 0),es)

theorem mem_flag (x : Fin N) (A : Finset (Fin N)) : x.val ∈ flag A ↔ x ∈ A := by
  simp only [flag,List.mem_map,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun ⟨y,⟨_,hy⟩,he⟩ => Fin.ext he ▸ hy,
    fun h => ⟨x,⟨by simp,h⟩,rfl⟩⟩

theorem flag_test {f : ℕ → Bool} (h : ∀ x : Fin N, f x.val = true ↔ x ∈ A) :
    (vertices (pack d π ps)).filter f = flag A := by
  rw [pack_vertices,List.filter_map,flag]
  have e : f ∘ Fin.val = fun x : Fin N => decide (x ∈ A) := by
    funext x
    rw [Bool.eq_iff_iff,Function.comp_apply,decide_eq_true_eq,h]
  rw [e]

theorem minus_pack :
    minus (pack d π ps) (flag A) = flag Aᶜ := by
  apply flag_test
  intro x; simp [mem_flag]

theorem meet_pack :
    meet (pack d π ps) (flag D) (flag A) = flag (D ∩ A) := by
  apply flag_test
  intro x; simp [mem_flag]

theorem layer_pack (t : Fin N) :
    layer (pack d π ps) s.val t.val = flag (ball d s t) := by
  apply flag_test
  intro x
  rw [decide_eq_true_eq,ball,Finset.mem_filter]
  simp [pack,distRaw_pack]

theorem full_flag : flag (Finset.univ : Finset (Fin N)) = List.range N := by
  simp [flag]

theorem prefix_pack :
    prefixList (pack d π ps) s.val = (masks (List.finRange N) d s).map flag := by
  rw [prefixList,masks,List.map_cons,full_flag]
  congr 1
  rw [pack_vertices,List.map_map,List.map_map]
  exact List.map_congr_left (fun _ _ => layer_pack _)

theorem in_region {V : Type} [Fintype V] [DecidableEq V]
    (x : V) (d : V → V → ℚ) (C : Finset V) (e : V × V) :
    x ∈ region d C e ↔ ∃ c ∈ C, d x c ≤ pairCost d e :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem zone_pack (l : List (Fin N)) (e : Fin N × Fin N) :
    zone (pack d π ps) (l.map Fin.val) (edge e) = flag (region d l.toFinset e) := by
  apply flag_test
  intro x
  rw [List.any_eq_true,in_region]
  simp [List.mem_map,pack,edge,pairCost,distRaw_pack]

theorem masked_pack :
    masked (pack d π ps) (flag A) (demands qs) = pack d (restrictTo π A) qs := by
  rw [masked,pack_vertices,List.map_map]
  simp only [pack,Function.comp_def,mem_flag,prize_get]
  rw [List.ofFn_eq_map (f := restrictTo π A)]
  rfl

theorem vertices_time : ComputableInPolyTime vertices encQ citiesEnc :=
  range.comp (fst _ _)

theorem minus_time : ComputableInPolyTime (fun z : Q × List ℕ => minus z.1 z.2)
    (encProd encQ citiesEnc) citiesEnc := by
  let z := id' (encIn := encProd (encProd encQ citiesEnc) encUnary)
  exact keep (vertices_time.comp (fst _ _)) (bool_not.comp (decide_mem z.fst'.snd' z.snd'))

theorem meet_time : ComputableInPolyTime (fun z : Q × (List ℕ × List ℕ) => meet z.1 z.2.1 z.2.2)
    (encProd encQ (encProd citiesEnc citiesEnc)) citiesEnc := by
  let z := id' (encIn := encProd (encProd encQ (encProd citiesEnc citiesEnc)) encUnary)
  exact keep (vertices_time.comp (fst _ _)) (bool_and' (decide_mem z.fst'.snd'.fst' z.snd')
    (decide_mem z.fst'.snd'.snd' z.snd'))

theorem layer_time : ComputableInPolyTime (fun z : (Q × ℕ) × ℕ => layer z.1.1 z.1.2 z.2)
    (encProd (encProd encQ encUnary) encUnary) citiesEnc := by
  let z := id' (encIn := encProd (encProd (encProd encQ encUnary) encUnary) encUnary)
  let m := z.fst'.fst'.fst'.snd'.fst'
  let a := z.fst'.fst'.snd'
  exact keep (vertices_time.comp (fst _ _).fst')
    (rat_lt' (distRaw_time.comp (m.prod (a.prod z.snd')))
      (distRaw_time.comp (m.prod (a.prod z.fst'.snd'))))

theorem prefix_time : ComputableInPolyTime (fun z : Q × ℕ => prefixList z.1 z.2)
    (encProd encQ encUnary) encB := by
  let vs := vertices_time.comp (fst encQ encUnary)
  exact push vs (over vs layer_time)

theorem zone_time : ComputableInPolyTime (fun z : Q × List ℕ × E => zone z.1 z.2.1 z.2.2)
    (encProd encQ (encProd citiesEnc encE)) citiesEnc := by
  let z := id' (encIn := encProd (encProd (encProd encQ (encProd citiesEnc encE)) encUnary) encUnary)
  let m := z.fst'.fst'.fst'.snd'.fst'
  let t := rat_le' (distRaw_time.comp (m.prod (z.fst'.snd'.prod z.snd')))
    (distRaw_time.comp (m.prod z.fst'.fst'.snd'.snd'))
  exact keep (vertices_time.comp (fst _ _)) (anyWith t id' (fst _ _).snd'.fst')

theorem masked_time : ComputableInPolyTime (fun z : Q × List ℕ × Es => masked z.1 z.2.1 z.2.2)
    (encProd encQ (encProd citiesEnc encEs)) encQ := by
  let x := id' (encIn := encProd encQ (encProd citiesEnc encEs))
  let z := id' (encIn := encProd (encProd encQ (encProd citiesEnc encEs)) encUnary)
  let t := (decide_mem z.fst'.snd'.fst' z.snd').ite_decide
    (listGetDWithInput z.fst'.fst'.snd'.snd'.fst' z.snd' 0) (const 0)
  exact x.fst'.fst'.prod (x.fst'.snd'.fst'.prod
    ((over (vertices_time.comp x.fst') t).prod x.snd'.snd'))

end PCTSP.RoutingReduction.Tape
