module

public import PCTSP.RoutingPatternTapeV13
public import PCTSP.RoutingMultiV13

@[expose] public section

/-! A polynomial-time Φ solver from a fixed-demand path solver.
A candidate is represented by its endpoint pairs and the lists of interior
vertices of its paths. The returned data determine both the visited vertices
and all traversals. Costs include the penalties outside the union of paths. -/
namespace PCTSP.RoutingReduction.Tape
open Model Ordered RuntimeOrdered
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 2300000

abbrev PhiInput := Q × TermData
abbrev PhiOutput := Es × Bs
abbrev PhiMachine := PhiInput → PhiOutput
abbrev phiInputEnc := encProd encQ termEnc
abbrev phiOutputEnc := encProd encEs encB
abbrev PhiTimed (g : PhiMachine) := ComputableInPolyTime g phiInputEnc phiOutputEnc

def phiPack {N : ℕ} (d : Fin N → Fin N → ℚ) (π : Fin N → ℚ)
    (I T : Finset (Fin N)) (P : Finset (Finset (Fin N))) : PhiInput :=
  (pack d π [],terminals I T P)

/-- No promise on the approximation is used when proving the machine time bound. -/
def resetPairs (q : Q) (ps : Es) : Q := (q.1,q.2.1,q.2.2.1,ps)

def menu (k : ℕ) (u : PhiInput) :=
  let v := vertices u.1
  (words (v.product v) (widthPhi k)).filter (accepts (widthPhi k) u.2)

def trialPrice (f : MultiSolver) (q : Q) (ps : Es) :=
  price (resetPairs q ps) (f (resetPairs q ps))

def winner (f : MultiSolver) (q : Q) (xs : List Es) :=
  (xs.filter fun x => xs.all fun y => decide (trialPrice f q x ≤ trialPrice f q y)).headD []

def phiRun (k : ℕ) (f : MultiSolver) (u : PhiInput) : PhiOutput :=
  let es := winner f u.1 (menu k u)
  (es, f (resetPairs u.1 es))

theorem reset_time : ComputableInPolyTime (fun z : Q × Es => resetPairs z.1 z.2)
    (encProd encQ encEs) encQ := by
  let z := id' (encIn := encProd encQ encEs)
  exact z.fst'.fst'.prod (z.fst'.snd'.fst'.prod (z.fst'.snd'.snd'.fst'.prod z.snd'))

theorem menu_time (k : ℕ) : ComputableInPolyTime (menu k) phiInputEnc (encList encEs) := by
  let v := vertices_time.comp (fst encQ termEnc)
  let xs := (words_time encE (widthPhi k)).comp (cross v v)
  let z := id' (encIn := encProd phiInputEnc encEs)
  exact keep xs ((accepts_time _).comp (z.fst'.snd'.prod z.snd'))

theorem trial_time {f : MultiSolver} (hf : Timed f) : ComputableInPolyTime
    (fun z : Q × Es => trialPrice f z.1 z.2) (encProd encQ encEs) encRat :=
  price_time.comp (reset_time.prod (hf.comp reset_time))

theorem winner_time {f : MultiSolver} (hf : Timed f) : ComputableInPolyTime
    (fun z : Q × List Es => winner f z.1 z.2) (encProd encQ (encList encEs)) encEs := by
  let l := encProd encQ (encList encEs)
  let z := id' (encIn := encProd (encProd l encEs) encEs)
  let t := trial_time hf
  let a := t.comp (z.fst'.fst'.fst'.prod z.fst'.snd')
  let b := t.comp (z.fst'.fst'.fst'.prod z.snd')
  let test := allWith (rat_le' a b) id' (fst l encEs).snd'
  exact listHeadDWithInput (keep (snd _ _) test) (const [])

theorem phi_time {f : MultiSolver} (k : ℕ) (hf : Timed f) : PhiTimed (phiRun k f) := by
  let q := fst encQ termEnc
  let es := (winner_time hf).comp (q.prod (menu_time k))
  exact es.prod (hf.comp (reset_time.comp (q.prod es)))

variable {f : MultiSolver} {q : Q} {xs : List Es}
variable {N k : ℕ} {d : Fin N → Fin N → ℚ} {π : Fin N → ℚ}
variable {I T : Finset (Fin N)} {P : Finset (Finset (Fin N))} {s : Fin N}
variable {ps : List (Fin N × Fin N)} {ρ : ℚ}

theorem win_spec (hn : xs ≠ []) (f : MultiSolver) (q : Q) :
    winner f q xs ∈ xs ∧ ∀ x ∈ xs, trialPrice f q (winner f q xs) ≤ trialPrice f q x := by
  let ok := fun x => xs.all fun y => decide (trialPrice f q x ≤ trialPrice f q y)
  obtain ⟨x,hx,hm⟩ := xs.toFinset.exists_min_image (trialPrice f q)
    (by simpa [List.toFinset_nonempty_iff] using hn)
  have he : x ∈ xs.filter ok := List.mem_filter.mpr ⟨List.mem_toFinset.mp hx,
    List.all_eq_true.mpr (fun y hy => decide_eq_true (hm y (List.mem_toFinset.mpr hy)))⟩
  have hw : winner f q xs ∈ xs.filter ok := by
    change (xs.filter ok).headD [] ∈ xs.filter ok
    cases h : xs.filter ok with
    | nil => simp [h] at he
    | cons a l => simp
  obtain ⟨hw,hall⟩ := List.mem_filter.mp hw
  exact ⟨hw,fun y hy => of_decide_eq_true (List.all_eq_true.mp hall y hy)⟩

theorem in_menu {es : Es} :
    es ∈ menu k (phiPack d π I T P) ↔
      ∃ ps : List (Fin N × Fin N), es = demands ps ∧ ps.length ≤ widthPhi k ∧ Pattern I T P ps := by
  let vs := List.finRange N
  have hw : words ((vertices (pack d π [])).product (vertices (pack d π []))) (widthPhi k) =
      (words (vs.product vs) (widthPhi k)).map demands := by
    rw [pack_vertices,product_map,words_map]
    rfl
  simp only [menu,phiPack,hw,List.mem_filter,List.mem_map]
  constructor
  · rintro ⟨⟨ys,hy,rfl⟩,ht⟩
    exact ⟨ys,rfl,words_len hy,(accepts_iff (words_len hy)).mp ht⟩
  · rintro ⟨ys,rfl,hl,ht⟩
    exact ⟨⟨ys,mem_words (by simp [vs]) hl,rfl⟩,(accepts_iff hl).mpr ht⟩

theorem trial_spec (hf : MultiCorrect ρ (widthPhi k) f)
    (hd : Split.Metric d) (hn : ∀ x, 0 ≤ π x) (hl : ps.length ≤ widthPhi k) :
    ∃ a : Answer ps, f (resetPairs (pack d π []) (demands ps)) = out a ∧
      trialPrice f (pack d π []) (demands ps) = value (pairCost d) π a.sites a.used ∧
      ∀ U m, Paths (pairs (Fin N)) ps U m →
        value (pairCost d) π a.sites a.used ≤ ρ * value (pairCost d) π U m := by
  obtain ⟨ys,W,n,ho,hx,hb⟩ := hf N d π ps hd hn hl
  rw [pack_eq] at ho
  let a : Answer ps := ⟨W,n,ys,hx⟩
  have he : f (pack d π ps) = out a := ho
  refine ⟨a,he,?_,hb⟩
  change price (pack d π ps) (f (pack d π ps)) = _
  rw [he]
  exact price_exact hd a

def PhiCorrect (ρ : ℚ) (k : ℕ) (g : PhiMachine) : Prop :=
  ∀ (N : ℕ) (d : Fin N → Fin N → ℚ) (π : Fin N → ℚ)
    (I T : Finset (Fin N)) (P : Finset (Finset (Fin N))),
    Split.Metric d → (∀ v, 0 ≤ π v) → I.card ≤ k → I.Nonempty →
    T ⊆ I → Even T.card → (∀ D ∈ P, D ⊆ I) →
    ∃ (ps : List (Fin N × Fin N)) (ys : Blocks (Fin N)) (W : Finset (Fin N)) (n : Fin N × Fin N → ℕ),
      g (phiPack d π I T P) = (demands ps,blocks ys) ∧
      PartRoutes ps ys W n ∧ Phi I T P W n ∧
      ∀ U m, Phi I T P U m → value (pairCost d) π W n ≤ ρ * value (pairCost d) π U m

theorem phi_correct (hf : MultiCorrect ρ (widthPhi k) f) :
    PhiCorrect ρ k (phiRun k f) := by
  intro N d π I T P hd hn hk hne hT he hP
  obtain ⟨s,hs⟩ := hne
  let u := phiPack d π I T P
  have cover (U m) (p : Phi I T P U m) :
      ∃ ps, demands ps ∈ menu k u ∧ ps.length ≤ widthPhi k ∧ Paths (pairs (Fin N)) ps U m := by
    obtain ⟨ps,q,hl,hi,hL⟩ := p.refinement ⟨s,hs⟩ hT hk
    exact ⟨ps,in_menu.mpr ⟨ps,rfl,hl,pattern_complete p hP q hi hL⟩,hl,q⟩
  obtain ⟨zs,hz,_⟩ := cover _ _ (star_phi hs hT he hP)
  have hne' : menu k u ≠ [] := fun h => by simp [h] at hz
  obtain ⟨hw,hbest⟩ := win_spec hne' f u.1
  obtain ⟨ps,hps,hl,hpat⟩ := in_menu.mp hw
  obtain ⟨a,ha,ha',_⟩ := trial_spec hf hd hn hl
  refine ⟨ps,a.blocks,a.sites,a.used,?_,a.tracks,pattern_sound hpat hT hP a.ok,?_⟩
  · change (winner f u.1 (menu k u),f (resetPairs u.1 (winner f u.1 (menu k u)))) = _
    rw [hps]
    exact Prod.ext rfl ha
  intro U m p
  obtain ⟨ys,hy,hy',hq⟩ := cover U m p
  obtain ⟨b,_,hb,hval⟩ := trial_spec hf hd hn hy'
  have h := hbest _ hy
  rw [hps] at h
  change trialPrice f (pack d π []) _ ≤ trialPrice f (pack d π []) _ at h
  rw [ha',hb] at h
  exact h.trans (hval _ _ hq)

theorem strict_phi_time {ε : ℚ} (he : 0 < ε) (hu : ε ≤ 1/2)
    {r : RuntimeSubtour.Rounder} (hr : RuntimeSubtour.GivenOptimalCorrect ε r)
    (ht : ComputableInPolyTime r RuntimeSubtour.givenInputEnc RuntimeMetricOutput.cityEnc)
    (k : ℕ) :
    ∃ g : PhiMachine, PhiCorrect (3/2-ε^3/24) k g ∧ PhiTimed g := by
  obtain ⟨f,hf,hft⟩ := strict_multi he hu hr ht (widthPhi k)
  exact ⟨phiRun k f,phi_correct hf,phi_time k hft⟩

end PCTSP.RoutingReduction.Tape
