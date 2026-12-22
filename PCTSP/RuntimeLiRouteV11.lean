module

public import PCTSP.RuntimeLiStrollV11
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix

@[expose] public section

/-! Native Euler-list decoding of an open undirected stroll. Add one
s--t edge, decode a closed route, then cut at one occurrence of that
edge and rotate; the start is reported explicitly, since either
orientation represents the same undirected stroll. -/
namespace PCTSP.RuntimeLiRoute
open Finset Model RoutingBase RuntimeGraphOps
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

abbrev Cut := ℕ × RuntimeEuler.Route
abbrev cutEnc := encProd encUnary RuntimeEuler.routeEnc

def cut (e : ℕ) (p : RuntimeEuler.Route) : Cut :=
  let pred := fun a : RuntimeEuler.Arc => !(decide (a.1 = e))
  let a := p.takeWhile pred
  let b := p.dropWhile pred
  ((b.getD 0 (0,0)).2,b.drop 1 ++ a)

theorem cut_time : ComputableInPolyTime (fun z : ℕ × RuntimeEuler.Route => cut z.1 z.2)
    (encProd encUnary RuntimeEuler.routeEnc) cutEnc := by
  have pred : ComputableInPolyTime (fun z : (ℕ × RuntimeEuler.Route) × RuntimeEuler.Arc => !(decide (z.2.1 = z.1.1)))
      (encProd (encProd encUnary RuntimeEuler.routeEnc) RuntimeEuler.arcEnc) encBool := by
    simpa [Function.comp_def] using bool_not.comp ((snd (encProd encUnary RuntimeEuler.routeEnc) RuntimeEuler.arcEnc).fst'.decide_eq'
      ((fst (encProd encUnary RuntimeEuler.routeEnc) RuntimeEuler.arcEnc).fst'))
  let a := takeWhileWithInput (pred := fun (z : ℕ × RuntimeEuler.Route) (a : RuntimeEuler.Arc) => !(decide (a.1 = z.1))) (snd encUnary RuntimeEuler.routeEnc) pred
  let b := dropWhileWithInput (pred := fun (z : ℕ × RuntimeEuler.Route) (a : RuntimeEuler.Arc) => !(decide (a.1 = z.1))) (snd encUnary RuntimeEuler.routeEnc) pred
  exact (listGetDWithInput b (const 0) (0,0)).snd'.prod
    (listAppend' (RuntimeEuler.drop_time.comp (b.prod (const 1))) a)

section Typed
variable {V E : Type} [DecidableEq V] [DecidableEq E]
open ExecutableEulerV8
variable {g : Graph V E} {r : V} {e : E} {p q : ExecutableEulerV8.Route V E}

theorem split_used (h : 0 < counts p e) :
    ∃ (A B : ExecutableEulerV8.Route V E) (z : V),
      p = A ++ (e,z)::B ∧ (∀ a ∈ A, a.1 ≠ e) := by
  induction p with
  | nil => simp [ExecutableEulerV8.counts] at h
  | cons a p ih =>
    obtain ⟨f,z⟩ := a
    by_cases he : f = e
    · subst f
      exact ⟨[],p,z,rfl,by simp⟩
    · have hp : 0 < counts p e := by simpa [ExecutableEulerV8.counts,unitEdge,Ne.symm he] using h
      obtain ⟨A,B,w,rfl,hA⟩ := ih hp
      refine ⟨(f,z)::A,B,w,rfl,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact he
      · exact hA _ ha

theorem valid_parts {A B : ExecutableEulerV8.Route V E} {z : V}
    (hv : Valid g r (A ++ (e,z)::B)) :
    Valid g r A ∧ Adj g e (finish r A) z ∧ Valid g z B := by
  induction A generalizing r with
  | nil => exact ⟨trivial,hv.1,hv.2⟩
  | cons a A ih =>
    obtain ⟨f,w⟩ := a
    obtain ⟨hA,he,hB⟩ := ih hv.2
    exact ⟨⟨hv.1,hA⟩,he,hB⟩

theorem rotated {A B : ExecutableEulerV8.Route V E} {z s t : V} {W : Finset V}
    {n : E → ℕ} (h : Valid g r (A ++ (e,z)::B))
    (hf : finish r (A ++ (e,z)::B) = r)
    (hw : visits r (A ++ (e,z)::B) = W)
    (hn : counts (A ++ (e,z)::B) = n + unitEdge e)
    (he : Adj g e s t) :
    Valid g z (B++A) ∧ visits z (B++A) = W ∧ counts (B++A) = n ∧
      ((z = s ∧ finish z (B++A) = t) ∨ (z = t ∧ finish z (B++A) = s)) := by
  obtain ⟨hA,hd,hB⟩ := valid_parts h
  rw [finish_append] at hf
  change finish z B = r at hf
  refine ⟨valid_append z B A hB (hf.symm ▸ hA),?_,?_,?_⟩
  · rw [visits_append,hf]
    rw [visits_append] at hw
    change visits r A ∪ insert (finish r A) (visits z B) = W at hw
    rw [← hw,union_comm]
    have hm : finish r A ∈ visits r A := (toWalk r A hA).finish
    ext x
    simp
    intro hx
    subst x
    exact Or.inl hm
  · rw [counts_append] at hn ⊢
    change counts A + (unitEdge e + counts B) = n + unitEdge e at hn
    have hh : counts B + counts A + unitEdge e = n + unitEdge e := by
      rwa [show counts B + counts A + unitEdge e = counts A + (unitEdge e + counts B) from by ac_rfl]
    exact add_right_cancel hh
  · rw [finish_append,hf]
    rcases he with he|he <;> rcases hd with hd|hd <;> simp_all <;> tauto

end Typed

section Raw
variable (p : RuntimeInputV9.Input) (h : RuntimeInputV9.Valid p)
local notation "V" => Fin (RuntimeInputV9.n p)
local notation "E" => Fin (RuntimeInputV9.m p)
local notation "g" => RuntimeInputV9.typedGraph p h
local notation "r" => RuntimeInputV9.typedRoot p h
local notation "v" => Equiv.refl V
local notation "k" => Equiv.refl E

theorem cut_pack (e : E) (z : V) (A B : ExecutableEulerV8.Route V E)
    (hA : ∀ a ∈ A, a.1 ≠ e) :
    cut e.val (RuntimeEuler.packRoute v k (A ++ (e,z)::B)) =
      (z.val,RuntimeEuler.packRoute v k (B++A)) := by
  unfold cut
  have hh : ∀ a ∈ RuntimeEuler.packRoute v k A, a.1 ≠ e.val := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    simpa [← Fin.ext_iff] using hA b hb
  have packEq : RuntimeEuler.packRoute v k (A ++ (e,z)::B) =
      RuntimeEuler.packRoute v k A ++ (e.val,z.val)::RuntimeEuler.packRoute v k B := by
    simp [RuntimeEuler.packRoute]
  rw [packEq]
  let C := RuntimeEuler.packRoute v k A
  let D := RuntimeEuler.packRoute v k B
  have aux : ∀ C : RuntimeEuler.Route, (∀ a ∈ C, a.1 ≠ e.val) →
      (C ++ (e.val,z.val)::D).takeWhile (fun a => !(decide (a.1 = e.val))) = C ∧
      (C ++ (e.val,z.val)::D).dropWhile (fun a => !(decide (a.1 = e.val))) = (e.val,z.val)::D := by
    intro C hC
    induction C with
    | nil => simp
    | cons a C ih =>
      have hn := hC a (by simp)
      have hc : ∀ b ∈ C, b.1 ≠ e.val := fun b hb => hC b (by simp [hb])
      obtain ⟨ha,hb⟩ := ih hc
      simp [hn,ha,hb]
  obtain ⟨ha,hb⟩ := aux C hh
  dsimp only
  rw [ha,hb]
  simp [C,D,RuntimeEuler.packRoute]

end Raw

abbrev DecodeInput := RuntimeInputV9.Input × (ℕ × List ℕ)
abbrev decodeInputEnc := encProd RuntimeInputV9.inputEnc (encProd encUnary RuntimeEuler.multiplicityEnc)

def decode (p : DecodeInput) : Cut :=
  let ns := RuntimeLiStroll.bump p.2.2 p.2.1 true
  let route := RuntimeEuler.decode ((RuntimeInputV9.rawNet p.1,ns),(RuntimeInputV9.root p.1,ns.sum))
  cut p.2.1 route

theorem decode_time : ComputableInPolyTime decode decodeInputEnc cutEnc := by
  let p := fst RuntimeInputV9.inputEnc (encProd encUnary RuntimeEuler.multiplicityEnc)
  let q := snd RuntimeInputV9.inputEnc (encProd encUnary RuntimeEuler.multiplicityEnc)
  let ns := RuntimeLiStroll.bump_time.comp (q.snd'.prod (q.fst'.prod (const true)))
  let route := RuntimeEuler.decode_time.comp (((RuntimeInputV9.rawNet_time.comp p).prod ns).prod
    ((RuntimeInputV9.root_time.comp p).prod (unary_sum.comp ns)))
  exact cut_time.comp (q.fst'.prod route)

section Spec
open ExecutableEulerV8
variable (p : RuntimeInputV9.Input) (h : RuntimeInputV9.Valid p)
local notation "V" => Fin (RuntimeInputV9.n p)
local notation "E" => Fin (RuntimeInputV9.m p)
local notation "g" => RuntimeInputV9.typedGraph p h
local notation "r" => RuntimeInputV9.typedRoot p h
local notation "v" => Equiv.refl V
local notation "k" => Equiv.refl E

theorem decode_spec (t : V) (e : E) (W : Finset V) (n : E → ℕ)
    (hw : Walk g r t W n) (he : Adj g e r t) :
    ∃ (z : V) (q : ExecutableEulerV8.Route V E),
      decode (p,(e.val,RuntimeEuler.packN k n)) = (z.val,RuntimeEuler.packRoute v k q) ∧
      Valid g z q ∧ visits z q = W ∧ counts q = n ∧
      ((z = r ∧ finish z q = t) ∨ (z = t ∧ finish z q = r)) := by
  have he' : Adj g e t r := by rcases he with h|h; exact Or.inr ⟨h.1,h.2⟩; exact Or.inl ⟨h.1,h.2⟩
  have hclosed := hw.append (Walk.one he')
  have hset : W ∪ {t,r} = W := by
    ext x; simp [hw.finish,hw.start]
  rw [hset] at hclosed
  let ns := n + unitEdge e
  have htour : Tour g r W ns := hclosed.tour
  let P := ExecutableEulerV8.decode g (RuntimeEuler.order k) r ns
  have hs := ExecutableEulerV8.decode_spec htour (RuntimeEuler.order k) (RuntimeEuler.order_all k)
  change Valid g r P ∧ finish r P = r ∧ counts P = ns ∧ visits r P = W ∧ _ at hs
  have hpos : 0 < counts P e := by rw [hs.2.2.1]; simp [ns,unitEdge]
  obtain ⟨A,B,z,hP,hA⟩ := split_used hpos
  have hv := hs.1
  have hf := hs.2.1
  have hn := hs.2.2.1
  have hW := hs.2.2.2.1
  rw [hP] at hv hf hn hW
  obtain ⟨hv',hW',hn',hf'⟩ := rotated hv hf hW hn he
  refine ⟨z,B++A,?_,hv',hW',hn',hf'⟩
  unfold decode
  rw [RuntimeLiStroll.bump_pack]
  change cut e.val (RuntimeEuler.decode ((RuntimeInputV9.rawNet p,RuntimeEuler.packN k ns),
    ((r).val,(RuntimeEuler.packN k ns).sum))) = _
  have hsum : (RuntimeEuler.packN k ns).sum = total ns := by
    simp [RuntimeEuler.packN,total,List.sum_ofFn,Function.comp_def]
  rw [hsum,RuntimePreprocess.rawNet_netPack p h]
  change cut e.val (RuntimeEuler.decode ((RuntimeEuler.net g v k,RuntimeEuler.packN k ns),
    ((v r).val,total ns))) = _
  rw [RuntimeEuler.decode_spec]
  change cut e.val (RuntimeEuler.packRoute v k P) = _
  rw [hP]
  exact cut_pack p e z A B hA

#print axioms decode_time
#print axioms decode_spec
end Spec

abbrev Output := RuntimeLiStroll.Result × Cut
abbrev outputEnc := encProd RuntimeLiStroll.resultEnc cutEnc

def run (A : RuntimeInputV9.Input → RuntimePipeline.Output) (p : RuntimeLiStroll.Input) : Output :=
  let o := RuntimeLiStroll.run A p
  (o,decode (p.1,(p.2.2,o.2.2)))

theorem run_time {A : RuntimeInputV9.Input → RuntimePipeline.Output}
    (ht : ComputableInPolyTime A RuntimeInputV9.inputEnc RuntimePipeline.outputEnc) :
    ComputableInPolyTime (run A) RuntimeLiStroll.inputEnc outputEnc := by
  let p := id' (encIn := RuntimeLiStroll.inputEnc)
  let o := RuntimeLiStroll.run_time ht
  exact o.prod (decode_time.comp (p.fst'.prod (p.snd'.snd'.prod o.snd'.snd')))

section Spec2
open ExecutableEulerV8
variable (p : RuntimeInputV9.Input) (h : RuntimeInputV9.Valid p)
local notation "V" => Fin (RuntimeInputV9.n p)
local notation "E" => Fin (RuntimeInputV9.m p)
local notation "g" => RuntimeInputV9.typedGraph p h
local notation "r" => RuntimeInputV9.typedRoot p h
local notation "c" => RuntimeInputV9.typedCost p
local notation "π" => RuntimeInputV9.typedPrize p
local notation "v" => Equiv.refl V
local notation "k" => Equiv.refl E

theorem run_spec {ρ : ℚ} (hρ : 0 ≤ ρ)
    {A : RuntimeInputV9.Input → RuntimePipeline.Output}
    (hA : ∀ q (hq : RuntimeInputV9.Valid q), Connected (RuntimeInputV9.typedGraph q hq) →
      RuntimePipeline.Correct q hq (A q) ρ)
    (conn : Connected g) (t : V) (e : E) (he : Adj g e r t) :
    ∃ (W : Finset V) (n : E → ℕ) (z : V) (q : ExecutableEulerV8.Route V E),
      run A (p,(t.val,e.val)) =
        ((true,(mask v W,RuntimeEuler.packN k n)),(z.val,RuntimeEuler.packRoute v k q)) ∧
      Valid g z q ∧ visits z q = W ∧ ExecutableEulerV8.counts q = n ∧
      ((z = r ∧ finish z q = t) ∨ (z = t ∧ finish z q = r)) ∧
      ∀ U m, Walk g r t U m → value c π W n ≤ ρ * value c π U m + c e := by
  obtain ⟨W,n,hout,hw,hcost⟩ := RuntimeLiStroll.run_spec p h hρ hA conn t e he
  obtain ⟨z,q,hdec,hv,hvis,hcnt,hend⟩ := decode_spec p h t e W n hw he
  refine ⟨W,n,z,q,?_,hv,hvis,hcnt,hend,hcost⟩
  unfold run
  rw [hout]
  exact congrArg (fun x => ((true,(mask v W,RuntimeEuler.packN k n)),x)) hdec

end Spec2

/-- Uniform fully native route-producing additive approximation. -/
theorem uniform_three_halves : ∃ K : RuntimeJoinInput.KBound,
    ComputableInPolyTime (run (RuntimePipeline.run K)) RuntimeLiStroll.inputEnc outputEnc ∧
      ∀ p (h : RuntimeInputV9.Valid p),
        let g := RuntimeInputV9.typedGraph p h
        let r := RuntimeInputV9.typedRoot p h
        let c := RuntimeInputV9.typedCost p
        let π := RuntimeInputV9.typedPrize p
        ∀ (t : Fin (RuntimeInputV9.n p)) (e : Fin (RuntimeInputV9.m p)),
          Connected g → Adj g e r t →
          ∃ (W : Finset (Fin (RuntimeInputV9.n p))) (n : Fin (RuntimeInputV9.m p) → ℕ)
            (z : Fin (RuntimeInputV9.n p)) (q : ExecutableEulerV8.Route (Fin (RuntimeInputV9.n p)) (Fin (RuntimeInputV9.m p))),
            run (RuntimePipeline.run K) (p,(t.val,e.val)) =
              ((true,(mask (Equiv.refl _) W,RuntimeEuler.packN (Equiv.refl _) n)),
                (z.val,RuntimeEuler.packRoute (Equiv.refl _) (Equiv.refl _) q)) ∧
            ExecutableEulerV8.Valid g z q ∧ ExecutableEulerV8.visits z q = W ∧ ExecutableEulerV8.counts q = n ∧
            ((z = r ∧ ExecutableEulerV8.finish z q = t) ∨ (z = t ∧ ExecutableEulerV8.finish z q = r)) ∧
            ∀ U m, Walk g r t U m → value c π W n ≤ (3/2) * value c π U m + c e := by
  obtain ⟨K,hK,hA⟩ := RuntimePipeline.uniform_three_halves
  exact ⟨K,run_time hK,fun p h t e conn he => run_spec p h (by norm_num) hA conn t e he⟩

#print axioms run_time
#print axioms run_spec
#print axioms uniform_three_halves
end PCTSP.RuntimeLiRoute
