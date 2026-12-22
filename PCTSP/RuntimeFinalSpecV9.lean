module

public import PCTSP.RuntimeFinalV9
public import PCTSP.RuntimeRootPruneBridgeV9
public import PCTSP.RuntimeEulerBridgeV8
public import PCTSP.PointwiseAssemblyV7
public import PCTSP.GrowthV8Trace

@[expose] public section

namespace PCTSP.RuntimeFinal
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
open Finset Model WTAP.Frontier.Flow WTAP.Frontier.ParityCut RuntimeGraphOps
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ}

section Basic
variable (g : Graph V E) (v : V ≃ Fin nv) (k : E ≃ Fin ne)

theorem incident_mask (J : Finset E) (x : V) (e : E) :
    incident (netPack g v k) (mask k J) (v x).val (k e).val =
      decide (e ∈ J ∧ (g.a e = x ∨ g.b e = x)) := by
  unfold incident
  rw [mask_get,netPack_record]
  simp [← Fin.ext_iff]

theorem hasIncident_mask (J : Finset E) (x : V) :
    hasIncident (netPack g v k) (mask k J) (v x).val =
      decide (x ∈ J.image g.a ∪ J.image g.b) := by
  unfold hasIncident
  rw [netPack_length]
  rcases h : (List.range ne).find? (incident (netPack g v k) (mask k J) (v x).val) with _|i
  · have hn : x ∉ J.image g.a ∪ J.image g.b := by
      intro hx
      rcases mem_union.mp hx with ha|hb
      · obtain ⟨e,he,he'⟩ := mem_image.mp ha
        have hbad := List.find?_eq_none.mp h (k e).val (List.mem_range.mpr (k e).isLt)
        simp [incident_mask,he,he'] at hbad
      · obtain ⟨e,he,he'⟩ := mem_image.mp hb
        have hbad := List.find?_eq_none.mp h (k e).val (List.mem_range.mpr (k e).isLt)
        simp [incident_mask,he,he'] at hbad
    simp [hn]
  · have hi : i < ne := List.mem_range.mp (List.mem_of_find?_eq_some h)
    let e := k.symm ⟨i,hi⟩
    have he : (k e).val = i := by simp [e]
    have hc := List.find?_some h
    rw [← he,incident_mask] at hc
    obtain ⟨hJ,ha|hb⟩ := of_decide_eq_true hc
    · simp [show x ∈ J.image g.a from mem_image.mpr ⟨e,hJ,ha⟩]
    · simp [show x ∈ J.image g.b from mem_image.mpr ⟨e,hJ,hb⟩]

theorem marks_mask (K : Finset V) (J : Finset E) :
    marks (netPack g v k) (mask v K) (mask k J) = mask v (Model.marks g K J) := by
  unfold marks
  rw [netPack_n]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨x,rfl⟩ := v.surjective i
  rw [mask_get,hasIncident_mask]
  simp [Model.marks]

theorem multiplicities_mask (B J F : Finset E) :
    multiplicities (mask k B) (mask k J) (mask k F) =
      RuntimeEuler.packN k (Model.mult B J F) := by
  unfold multiplicities RuntimeEuler.packN
  rw [mask_length]
  apply WTAP.Frontier.Codec.tabulate
  intro i
  obtain ⟨e,rfl⟩ := k.surjective i
  rw [mask_get,mask_get,mask_get]
  simp [Model.mult,Function.comp_apply,Bool.toNat]

/-- Decoding the raw survivors fold, including an arbitrary initial mask. -/
theorem survivors_fold (R A : Finset V) (ps : List (Finset V)) :
    (ps.map (mask v)).foldl (survivorStep (mask v R)) (mask v A) =
      mask v (A ∪ ps.toFinset.biUnion (Growth.Forest.live R)) := by
  induction ps generalizing A with
  | nil => simp
  | cons C ps ih =>
    simp only [List.map_cons,List.foldl_cons,survivorStep,maskDisjoint_mask,List.toFinset_cons,biUnion_insert]
    by_cases h : Disjoint C R
    · simp [h,Growth.Forest.live,ih]
    · simp [h,Growth.Forest.live,maskOr_mask,ih,union_assoc]

theorem survivors_mask (R : Finset V) (ps : List (Finset V)) :
    survivors (mask v R) (ps.map (mask v)) =
      mask v (ps.toFinset.biUnion (Growth.Forest.live R)) := by
  unfold survivors
  rw [mask_length,emptyMask_mask v,survivors_fold]
  simp

end Basic

section Assembly
variable (g : Graph V E) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
variable (r : V) (K : Finset V) (B J : Finset E)
variable (log : List RuntimeScan.Merge) (frozen parts : List (Finset V))
local notation "R" => Model.marks g K J

def pack : Input := (((netPack g v k,(v r).val),(log,(frozen.map (mask v),parts.map (mask v)))),
  (mask v K,(mask k B,mask k J)))

local notation "p" => pack g v k r K B J log frozen parts

theorem marked_pack : marked p = mask v R := marks_mask g v k K J

theorem liveVertices_pack : liveVertices p =
    mask v (parts.toFinset.biUnion (Growth.Forest.live R)) := by
  unfold liveVertices
  rw [marked_pack]
  exact survivors_mask v R parts

theorem prune_pack (D : Finset E) (hscan : (scan p).2.1 = mask k D) :
    prune p = RuntimeRootPrune.prune
      (RuntimeRootPrune.packParams g v k R frozen,
       RuntimeRootPrune.packState v k (parts.toFinset.biUnion (Growth.Forest.live R),D)) := by
  unfold prune
  rw [marked_pack,liveVertices_pack,hscan]
  rfl

theorem mult_pack (W : Finset V) (F : Finset E) (hp : prune p = (mask v W,mask k F)) :
    mult p = RuntimeEuler.packN k (Model.mult B J F) := by
  unfold mult
  rw [hp]
  exact multiplicities_mask k B J F

end Assembly

section FinalCert
open Growth Scan
variable (g : Graph V E) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
variable (r : V) (K : Finset V) (B J : Finset E)
variable (log : List RuntimeScan.Merge) (frozen parts : List (Finset V))
variable {c : E → ℚ} {π : V → ℚ}
local notation "R" => Model.marks g K J
local notation "p" => pack g v k r K B J log frozen parts

theorem second_output (d : Finished g K false c (fun v => π v / 4))
    (hfrozen : ∀ C, C ∈ frozen ↔ d.inactiveSet C)
    (hparts : parts.toFinset = d.f.P)
    (hscan : ∃ (D : Finset E) (head : E → V),
      (scan p).2.1 = mask k D ∧ D ⊆ d.f.D ∧
      Scan.Result g d.f.fam (d.f.survivors R) R D head) :
    ∃ out : ExecutableGrowthV8.SecondOutput d (ind J) R,
      prune p = (mask v out.W,mask k out.F) := by
  obtain ⟨D,head,hD,hsub,hres⟩ := hscan
  have hp := prune_pack g v k r K B J log frozen parts D hD
  rw [hparts] at hp
  change prune p = RuntimeRootPrune.prune
    (RuntimeRootPrune.packParams g v k R frozen,RuntimeRootPrune.packState v k (d.f.survivors R,D)) at hp
  obtain ⟨W,F,hraw,pr⟩ := RuntimeRootPrune.prune_valid g v k R frozen d.inactiveSet
    hfrozen (d.f.retains R) hres.rooted
  have hk : K ⊆ R := subset_union_left
  have ends : ∀ e, ind J e ≠ 0 → g.a e ∈ R ∧ g.b e ∈ R := by
    intro e he
    have h : e ∈ J := by by_contra hn; simp [ind,hn] at he
    exact ⟨mem_union_right _ (mem_union_left _ (mem_image_of_mem _ h)),
      mem_union_right _ (mem_union_right _ (mem_image_of_mem _ h))⟩
  have excluded (x : V) (hx : x ∉ W) :
      (∑ S ∈ d.f.fam, d.pay S x) = π x / 4 ∧
      (∀ S ∈ d.f.fam, d.pay S x ≠ 0 → Disjoint S W) := by
    by_cases hw : x ∈ d.f.survivors R
    · obtain ⟨C,⟨hc,hi⟩,hr,hvC,hk'⟩ := pr.removed x hw hx
      obtain ⟨spent,loc⟩ := d.frozen C hc hi (hr.mono_right hk) x hvC
      exact ⟨spent,fun S hs hpay => hk'.mono_left (loc S hs hpay)⟩
    · obtain ⟨C,hc,hr,hvC,hwc⟩ := d.f.lost R x hw
      obtain ⟨spent,loc⟩ := d.final C hc (hr.mono_right hk) x hvC
      exact ⟨spent,fun S hs hpay => Disjoint.mono (loc S hs hpay) pr.sub hwc⟩
  have guard := hres.guard.sub pr.edges
  let out : ExecutableGrowthV8.SecondOutput d (ind J) R := by
    refine ⟨W,F,head,?_,pr.rooted⟩
    refine ⟨hk,ends,pr.marks,Subset.trans pr.edges hsub,guard.ends,?_,guard.one,guard.zero,
      fun S hs hi => pr.boundary S ⟨hs,hi⟩,?_,?_⟩
    · intro e he
      rcases guard.ends e he with ha|hb
      · rw [ha]; exact (pr.rooted.supp e he).1
      · rw [hb]; exact (pr.rooted.supp e he).2
    · exact fun x hx => (excluded x hx).1
    · exact fun S hs x hx => (excluded x hx).2 S hs
  exact ⟨out,hp.trans hraw⟩

#print axioms second_output
end FinalCert

end PCTSP.RuntimeFinal

namespace PCTSP.RuntimeFinal
open Finset Model WTAP.Frontier.Flow RuntimeGraphOps
open Model.PointwiseV7
variable {X Y : Type} [LinearOrder X] [Fintype X] [DecidableEq Y] [Fintype Y]
variable {nv ne : ℕ}
variable (g : Graph X Y) (v : X ≃ Fin nv) (k : Y ≃ Fin ne)
variable {r : X} {K T : Finset X} {B J : Finset Y}
variable {c : Y → ℚ} {π β : X → ℚ}
variable (log : List RuntimeScan.Merge) (frozen parts : List (Finset X))
local notation "R" => Model.marks g K J
local notation "p" => pack g v k r K B J log frozen parts

/-- Final raw route is the actual Euler decoder on the computed scan output,
and is an assembly with exactly the specified first tree, growth and join.
The one explicit interface is the reverse scan's mathematical certificate. -/
theorem finish_correct (tree : First.Trace g r c β K T B)
    (d : Growth.Finished g K false c (fun x => π x / 4))
    (hfrozen : ∀ C, C ∈ frozen ↔ d.inactiveSet C)
    (hparts : parts.toFinset = d.f.P)
    (hscan : ∃ (D : Finset Y) (head : Y → X),
      (scan p).2.1 = mask k D ∧ D ⊆ d.f.D ∧
      Scan.Result g d.f.fam (d.f.survivors R) R D head)
    (hj : Join g T J) (hm : Minimal g T J) :
    ∃ (a : Assembly g r c π β) (route : ExecutableEulerV8.Route X Y),
      a.K = K ∧ a.T = T ∧ a.B = B ∧ a.J = J ∧ a.grow.active = d.second.active ∧
      a.grow.dur = d.second.dur ∧
      finish p = (mask v a.W,(RuntimeEuler.packN k a.output,RuntimeEuler.packRoute v k route)) ∧
      ExecutableEulerV8.Valid g r route ∧ ExecutableEulerV8.finish r route = r ∧
      ExecutableEulerV8.visits r route = a.W ∧ ExecutableEulerV8.counts route = a.output ∧
      route.length ≤ 4*ne := by
  obtain ⟨out,hout⟩ := second_output g v k r K B J log frozen parts d hfrozen hparts hscan
  let a : Assembly g r c π β := ⟨K,T,B,tree,d.second,J,out.W,out.F,out.head,out.scanned,out.rooted,hj,hm⟩
  have hmult : mult p = RuntimeEuler.packN k a.output := mult_pack g v k r K B J log frozen parts out.W out.F hout
  obtain ⟨route,hr,hvalid,hclosed,hvis,hcounts,hlen⟩ := RuntimeEuler.decodePCTSP_spec
    g v k B J out.F r out.W a.tour
  refine ⟨a,route,rfl,rfl,rfl,rfl,rfl,rfl,?_,hvalid,hclosed,hvis,hcounts,hlen⟩
  unfold finish
  rw [hmult,hout]
  have hnet : net p = RuntimeEuler.net g v k := rfl
  have hroot : root p = (v r).val := rfl
  rw [hnet,hroot]
  congr 2

#print axioms finish_correct
end PCTSP.RuntimeFinal
