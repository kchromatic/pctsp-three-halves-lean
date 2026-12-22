module

public import PCTSP.RoutingMaskV13

@[expose] public section

/-! Permutation tests and reordering on tapes with a fixed demand bound. -/
namespace PCTSP.RoutingReduction.Tape
open Model Ordered RuntimeOrdered
open RuntimeSubtour (packMatrix distRaw distRaw_time distRaw_pack)
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {N k h w : ℕ} {d : Fin N → Fin N → ℚ} {π : Fin N → ℚ} {s : Fin N}
variable {ps qs rs : List (Fin N × Fin N)} {xs : Blocks (Fin N)} {D A : Finset (Fin N)}
variable {S : Solver (Fin N)} {F : Family (Fin N)} {G : GraphAlgo} {R : Root (Fin N)}

def permTest (a b : Es) :=
  (a ++ b).all fun p => decide (a.count p = b.count p)

theorem perm_time : ComputableInPolyTime (fun z : Es × Es => permTest z.1 z.2)
    (encProd encEs encEs) encBool := by
  let z := id' (encIn := encProd (encProd encEs encEs) encE)
  exact allWith (decide_eq' (countWithInput z.fst'.fst' z.snd')
    (countWithInput z.fst'.snd' z.snd')) id' (listAppend encE)

theorem edge_inj : Function.Injective (@edge N) := by
  intro a b h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem count_edge (p : Fin N × Fin N) :
    (demands ps).count (edge p) = ps.count p := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    simp only [demands,List.map_cons,List.count_cons,beq_iff_eq,
      edge_inj.eq_iff] at ih ⊢
    rw [ih]

theorem perm_pack : permTest (demands ps) (demands qs) = true ↔ ps.Perm qs := by
  rw [permTest,List.all_eq_true]
  constructor
  · intro h
    apply List.perm_iff_count.mpr
    intro x
    by_cases hm : x ∈ ps ++ qs
    · have h' := of_decide_eq_true (h (edge x) (by
        rw [demands,demands,← List.map_append]
        exact List.mem_map_of_mem hm))
      rwa [count_edge,count_edge] at h'
    simp at hm
    rw [List.count_eq_zero.mpr hm.1,List.count_eq_zero.mpr hm.2]
  · intro h p _
    exact decide_eq_true ((h.map edge).count_eq p)

abbrev Peeled := Es × List ℕ × Bs
abbrev peelEnc := encProd encEs (encProd citiesEnc encB)

def peel : ℕ → E × Es × Bs → Peeled
  | 0, _ => ([],[],[])
  | k+1, (e,ps,xs) =>
    if ps.isEmpty then ([],[],[])
    else if ps.headD (0,0) = e then (ps.tail,xs.headD [],xs.tail)
    else let v := peel k (e,ps.tail,xs.tail)
         (ps.headD (0,0)::v.1,v.2.1,xs.headD []::v.2.2)

abbrev peelInput := encProd encE (encProd encEs encB)

theorem peel_time (k : ℕ) : ComputableInPolyTime (peel k) peelInput peelEnc := by
  induction k with
  | zero => exact const ([],[],[])
  | succ k ih =>
    let z := id' (encIn := peelInput)
    let p := z.snd'.fst'
    let b := z.snd'.snd'
    let a := listHeadDWithInput p (const (0,0))
    let l := listHeadDWithInput b (const [])
    let t := (listTail encE).comp p
    let r := (listTail citiesEnc).comp b
    let v := ih.comp (z.fst'.prod (t.prod r))
    exact ((listIsEmpty' _).comp p).ite (const ([],[],[]))
      ((decide_eq' a z.fst').ite_decide (t.prod (l.prod r))
        ((push a v.fst').prod (v.snd'.fst'.prod (push l v.snd'.snd'))))

theorem peel_pack (e : Fin N × Fin N) (hl : ps.length ≤ k) (hx : xs.length = ps.length) :
    peel k (edge e,demands ps,blocks xs) =
      (demands (ps.erase e),(takeBlock e ps xs).1.map Fin.val,blocks (takeBlock e ps xs).2) := by
  induction k generalizing ps xs with
  | zero =>
    simp at hl
    simp [hl,peel,demands,blocks,takeBlock]
  | succ k ih =>
    cases ps with
    | nil => simp [peel,demands,takeBlock,blocks]
    | cons p ps =>
      cases xs with
      | nil => simp at hx
      | cons x xs =>
        simp only [List.length_cons,Nat.succ_le_succ_iff,Nat.succ.injEq] at hl hx
        have h := ih (ps := ps) (xs := xs) hl hx
        simp only [demands,blocks] at h ⊢
        by_cases he : p = e
        · subst p
          simp [peel,takeBlock]
        · simp [peel,takeBlock,edge_inj.eq_iff,he,h]

def arrange : ℕ → Es × Es × Bs → Bs
  | 0,_ => []
  | k+1,(ps,qs,xs) =>
    if ps.isEmpty then [] else
    let v := peel (k+1) (ps.headD (0,0),qs,xs)
    v.2.1 :: arrange k (ps.tail,v.1,v.2.2)

theorem arrange_time (k : ℕ) : ComputableInPolyTime (arrange k)
    (encProd encEs (encProd encEs encB)) encB := by
  induction k with
  | zero => exact const []
  | succ k ih =>
    let z := id' (encIn := encProd encEs (encProd encEs encB))
    let v := (peel_time (k+1)).comp ((listHeadDWithInput z.fst' (const (0,0))).prod z.snd')
    exact ((listIsEmpty' _).comp z.fst').ite (const [])
      (push v.snd'.fst' (ih.comp (((listTail encE).comp z.fst').prod (v.fst'.prod v.snd'.snd'))))

theorem arrange_pack (hl : ps.length ≤ k) (hp : ps.Perm qs)
    {W : Finset (Fin N)} {n : Fin N × Fin N → ℕ} (ht : PartRoutes qs xs W n) :
    arrange k (demands ps,demands qs,blocks xs) = blocks (reorder ps qs xs) := by
  induction k generalizing ps qs xs W n with
  | zero => simp at hl; simp [hl,arrange,blocks,reorder]
  | succ k ih =>
    cases ps with
    | nil => simp [arrange,demands,reorder,blocks]
    | cons p ps =>
      have h := takeBlock_spec ht (hp.mem_iff.mp List.mem_cons_self)
      have hh := peel_pack p (hp.length_eq ▸ hl : qs.length ≤ k+1) (blocks_length ht)
      have hp' := (List.cons_perm_iff_perm_erase.mp hp).2
      obtain ⟨a,b⟩ := p
      rw [arrange,reorder]
      simp only [show demands ((a,b)::ps) = edge (a,b)::demands ps from rfl,
        List.isEmpty_cons,Bool.false_eq_true,ite_false,List.headD_cons,hh,List.tail_cons]
      cases h with
      | cons w tail =>
        rw [ih (by simpa using hl) hp' tail]
        rfl

end PCTSP.RoutingReduction.Tape
