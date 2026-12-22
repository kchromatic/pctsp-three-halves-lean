module

public import PCTSP.RuntimeGrowthTapeV9
public import PCTSP.RuntimeGrowthTapeLoopSpecV9
public import PCTSP.GrowthScanCountV8

@[expose] public section

/-! The valid raw growth tape can dispense with the bit-length guard.
Every iteration of this actual unguarded computation is a legal sparse
prefix, and inherits the bit-size bound of v9. -/
namespace PCTSP.RuntimeGrowthTape
open Finset Growth WTAP.Frontier.Flow PCTSP.RuntimeGraphOps
open RuntimeScan (TypedMerge MergeHistory packMerge)
open Growth.Next (select sparseTable sparse_current Trigger Binding Tight)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}
variable {N M : ℕ} (v : V ≃ Fin N) (e : E ≃ Fin M)
local notation "inp" => packInput v e g Q flag c β

def rawPotential (p : Input) (s : State) : ℕ :=
  (rows s |>.filter live).length +
    ((List.range (n p)).filter (fun i => decide (spent (p,s) i < p.2.2.getD i 0))).length

theorem rawPotential_parts (p : Prefix g Q flag c β) (done : Bool) :
    (rows (p.encode v e done) |>.filter live).length = p.u.run.f.P.card := by
  simp only [Prefix.encode,packState,rows,List.filter_map,Function.comp_def,live,packRow,List.length_map]
  let a := p.rs.filter fun C => decide (C ∈ p.u.run.f.P)
  change a.length = _
  have hn := p.nodup.filter (fun C => decide (C ∈ p.u.run.f.P))
  rw [← List.toFinset_card_of_nodup hn]
  congr 1
  ext C
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => h.2,fun h => ⟨List.mem_toFinset.mp (p.fam.symm ▸ p.u.run.f.top h),h⟩⟩

theorem rawPotential_remaining (p : Prefix g Q flag c β) (done : Bool) :
    ((List.range (n inp)).filter
      (fun i => decide (spent (inp,p.encode v e done) i < inp.2.2.getD i 0))).length =
    p.u.run.remaining.card := by
  let a := vertexOrder v |>.filter fun j => decide (p.u.run.p.spent j < β j)
  have heq : List.range N = (vertexOrder v).map (fun j => (v j).val) := by
    simp [vertexOrder,List.map_map,Function.comp_def]
  have h : ((List.range (n inp)).filter
      (fun i => decide (spent (inp,p.encode v e done) i < inp.2.2.getD i 0))) =
      a.map (fun j => (v j).val) := by
    change ((List.range N).filter _) = _
    rw [heq,List.filter_map]
    congr 1
    unfold a
    congr 1
    funext j
    simp only [Function.comp_def]
    change decide (spent (packCurrent v e p.u.run p.rs (p.ls.map (packMerge v e)) done)
      (v j).val < (values v β).getD (v j).val 0) = _
    rw [spent_pack v e p.u.run p.rs _ done p.fam p.nodup,values_get]
  rw [h,List.length_map]
  have hn : (vertexOrder v).Nodup := by unfold vertexOrder; exact List.Nodup.map v.symm.injective (List.nodup_finRange N)
  have hn' := hn.filter (fun j => decide (p.u.run.p.spent j < β j))
  rw [← List.toFinset_card_of_nodup hn']
  congr 1
  ext j
  simp only [List.mem_toFinset,List.mem_filter,a,decide_eq_true_eq,Run.remaining,mem_filter,mem_univ,true_and]
  exact ⟨fun h => h.2,fun h => ⟨vertexOrder_complete v j,h⟩⟩

theorem rawPotential_pack (p : Prefix g Q flag c β) (done : Bool) :
    rawPotential inp (p.encode v e done) = p.u.run.potential := by
  unfold rawPotential Run.potential
  rw [rawPotential_parts,rawPotential_remaining]

theorem unguarded_eq_of_change (p : Input) (s t : State)
    (h : guardedStep p s = t) (hne : s ≠ t) : step (p,s) = t := by
  unfold guardedStep at h
  dsimp only at h
  split at h
  · exact h
  · exact (hne h).elim

theorem step_refine_unguarded (p : Prefix g Q flag c β)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty) (base : Q.Nonempty) :
    (∃ f : Finished g Q flag c β, FinishedMatch p f ∧
      step (inp,p.encode v e false) = p.encode v e true) ∨
    (∃ q : Prefix g Q flag c β, q.u.run.potential < p.u.run.potential ∧
      step (inp,p.encode v e false) = q.encode v e false) := by
  rcases step_refine v e p conn base with ⟨f,hf,hs⟩ | ⟨q,hq,hs⟩
  · refine .inl ⟨f,hf,unguarded_eq_of_change inp _ _ hs ?_⟩
    intro he
    have hh := congrArg Prod.snd he
    change false = true at hh
    contradiction
  · refine .inr ⟨q,hq,unguarded_eq_of_change inp _ _ hs ?_⟩
    intro he
    have hh := congrArg (rawPotential inp) he
    rw [rawPotential_pack,rawPotential_pack] at hh
    omega

/-- All unguarded intermediate tapes are valid and retain the same
state-size certificate. The arithmetic program need not evaluate the
binary encoding length, which could depend on coefficient magnitudes. -/
theorem unguarded_prefix (p : Prefix g Q flag c β) (done : Bool)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty) (base : Q.Nonempty)
    (j : ℕ) : ∃ q : Prefix g Q flag c β, ∃ d : Bool,
      ((fun s => step (inp,s))^[j] (p.encode v e done)) = q.encode v e d := by
  induction j with
  | zero => exact ⟨p,done,rfl⟩
  | succ j ih =>
    obtain ⟨q,d,hq⟩ := ih
    rw [Function.iterate_succ_apply',hq]
    cases d
    · rcases step_refine_unguarded v e q conn base with ⟨_,_,hh⟩ | ⟨z,_,hh⟩
      · exact ⟨q,true,hh⟩
      · exact ⟨z,false,hh⟩
    · exact ⟨q,true,by simp [step,Prefix.encode,packState]⟩

def fullUnguarded (p : Input) : State :=
  ((fun s => step (p,s))^[iterations p] (initial p))

theorem fullUnguarded_eq
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty) (base : Q.Nonempty)
    (hc : ∀ a, 0 ≤ c a) (hb : ∀ a, 0 ≤ β a) :
    fullUnguarded inp = full inp := by
  let p := initialPrefix (v := v) g Q flag c β base hc hb
  apply Eq.symm
  apply full_eq_unguarded
  intro i hi
  rw [initialPrefix_encode (v := v) (e := e) g Q flag c β base hc hb]
  obtain ⟨q,d,hq⟩ := unguarded_prefix v e p false conn base i
  rw [hq]
  exact q.encode_size v e d

theorem unguarded_prefix_bounds
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → (g.cut S).Nonempty) (base : Q.Nonempty)
    (hc : ∀ a, 0 ≤ c a) (hb : ∀ a, 0 ≤ β a) (j : ℕ) :
    let s := ((fun s => step (inp,s))^[j] (initial inp))
    (stateEnc s).length ≤ cap inp ∧ (rows s).length ≤ 2*N ∧ (log s).length ≤ 2*N := by
  let p := initialPrefix (v := v) g Q flag c β base hc hb
  dsimp only
  rw [initialPrefix_encode (v := v) (e := e) g Q flag c β base hc hb]
  obtain ⟨q,d,hq⟩ := unguarded_prefix v e p false conn base j
  rw [hq]
  refine ⟨q.encode_size v e d,?_,?_⟩
  · simp only [Prefix.encode,packState,rows,List.length_map]
    have h := q.u.run.f.sizes.1
    rw [(Fintype.card_congr v).trans (Fintype.card_fin N),← q.fam,List.toFinset_card_of_nodup q.nodup] at h
    omega
  · simp only [Prefix.encode,packState,log,List.length_map]
    have h := q.trail.count
    rw [(Fintype.card_congr v).trans (Fintype.card_fin N)] at h
    have hh := q.log_count
    omega

#print axioms fullUnguarded_eq
#print axioms unguarded_prefix_bounds
end PCTSP.RuntimeGrowthTape
