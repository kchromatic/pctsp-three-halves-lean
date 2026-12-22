module

public import PCTSP.RuntimeMixedInputV10
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum

@[expose] public section

/-! Native decoder using minimum multiplicities along each chain, followed
by the verified raw Euler decoder. The chain length is fixed, as required
by the approximation transfer. -/
namespace PCTSP.RuntimeMixed
open Finset Model Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow
open WTAP.Frontier.ParityCut
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

abbrev Counts := List ℕ
abbrev countsEnc := RuntimeEuler.multiplicityEnc
abbrev Route := RuntimeEuler.Route
abbrev routeEnc := RuntimeEuler.routeEnc
abbrev Arc := RuntimeEuler.Arc
abbrev Output := RuntimePipeline.Output
abbrev outputEnc := RuntimePipeline.outputEnc

def readCount (k : ℕ) (C : Counts) (e i : ℕ) : ℕ := C.getD (e*(k+1)+i) 0

def minLinks (k : ℕ) (C : Counts) (e : ℕ) : ℕ → ℕ
  | 0 => readCount k C e 0
  | j+1 => min (minLinks k C e j) (readCount k C e (j+1))

theorem readCount_time (k i : ℕ) : ComputableInPolyTime
    (fun z : Counts × ℕ => readCount k z.1 z.2 i) (encProd countsEnc encUnary) encUnary :=
  listGetDWithInput (fst _ _) (unary_add' (unary_mul' (snd _ _) (const (k+1))) (const i)) 0

theorem minLinks_time (k j : ℕ) : ComputableInPolyTime
    (fun z : Counts × ℕ => minLinks k z.1 z.2 j) (encProd countsEnc encUnary) encUnary := by
  induction j with
  | zero => exact readCount_time k 0
  | succ j ih => exact unary_min' ih (readCount_time k (j+1))

theorem minLinks_le (k : ℕ) (C : Counts) (e : ℕ) (j i : ℕ) (hi : i ≤ j) :
    minLinks k C e j ≤ readCount k C e i := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    subst i
    exact le_rfl
  | succ j ih =>
    change min (minLinks k C e j) _ ≤ _
    by_cases h : i ≤ j
    · exact (min_le_left _ _).trans (ih h)
    · have he : i = j+1 := by omega
      subst i
      exact min_le_right _ _

theorem minLinks_attains (k : ℕ) (C : Counts) (e : ℕ) (j : ℕ) :
    ∃ i ≤ j, minLinks k C e j = readCount k C e i := by
  induction j with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ j ih =>
    change ∃ i ≤ j+1, min (minLinks k C e j) (readCount k C e (j+1)) = _
    rcases le_total (minLinks k C e j) (readCount k C e (j+1)) with h|h
    · obtain ⟨i,hi,he⟩ := ih
      exact ⟨i,by omega,(min_eq_left h).trans he⟩
    · exact ⟨j+1,le_rfl,min_eq_right h⟩

def visitedAny (k : ℕ) (p : Input) (U : Mask) (e : ℕ) : Bool :=
  (List.range k).any fun i => U.getD (nv p+e*k+i) false

theorem visitedAny_time (k : ℕ) : ComputableInPolyTime
    (fun z : (Input × Mask) × ℕ => visitedAny k z.1.1 z.1.2 z.2)
    (encProd (encProd inputEnc maskEnc) encUnary) encBool := by
  let E := encProd (encProd inputEnc maskEnc) encUnary
  let x := fst E encUnary
  let i := snd E encUnary
  have n := RuntimeInputV9.n_time.comp x.fst'.fst'.fst'
  have t := unary_add' (unary_add' n (unary_mul' x.snd' (const k))) i
  exact anyWithInput (test := fun z i => z.1.2.getD (nv z.1.1+z.2*k+i) false)
    (const (encIn := E) (List.range k)) (listGetDWithInput x.fst'.snd' t false)

abbrev DecodeData := Input × (Mask × Counts)
abbrev decodeDataEnc := encProd inputEnc (encProd maskEnc countsEnc)

def newCount (k : ℕ) (p : DecodeData) (e : ℕ) : ℕ :=
  let w := minLinks k p.2.2 e k
  w + 2 * (if w = 0 ∧ visitedAny k p.1 p.2.1 e = true ∧
      2*(RuntimeInputV9.costs p.1.1).getD e 0 ≤ p.1.2.getD e 0 then 1 else 0)

theorem newCount_time (k : ℕ) : ComputableInPolyTime
    (fun z : DecodeData × ℕ => newCount k z.1 z.2) (encProd decodeDataEnc encUnary) encUnary := by
  let x := fst decodeDataEnc encUnary
  let j := snd decodeDataEnc encUnary
  have w := (minLinks_time k k).comp (x.snd'.snd'.prod j)
  have v := (visitedAny_time k).comp ((x.fst'.prod x.snd'.fst').prod j)
  have c := listGetDWithInput (RuntimeInputV9.costs_time.comp x.fst'.fst') j 0
  have prize := listGetDWithInput x.fst'.snd' j 0
  have choose := bool_and.comp ((w.decide_eq' (const 0)).prod (bool_and.comp (v.prod (rat_le' (rat_mul' (const 2) c) prize))))
  apply (unary_add' w (unary_mul' (const 2) (choose.ite (const 1) (const 0)))).of_enc_eq
  intro z
  simp [newCount]

def decodeCounts (k : ℕ) (p : DecodeData) : Counts :=
  (List.range (ne p.1)).map (newCount k p)

theorem decodeCounts_time (k : ℕ) : ComputableInPolyTime (decodeCounts k) decodeDataEnc countsEnc :=
  listTabulate (RuntimeInputV9.m_time.comp (fst inputEnc (encProd maskEnc countsEnc)).fst') (newCount_time k)

/-- The mask is rebuilt from the route that is actually decoded, not from
an arbitrary superset of the original subdivision visits. -/
def visit (p : RuntimeInputV9.Input) (route : Route) (j : ℕ) : Bool :=
  decide (j = RuntimeInputV9.root p) || route.any (fun a => decide (a.2 = j))
def visitMask (p : RuntimeInputV9.Input) (route : Route) : Mask :=
  (List.range (RuntimeInputV9.n p)).map (visit p route)

theorem visit_time : ComputableInPolyTime (fun z : (RuntimeInputV9.Input × Route) × ℕ => visit z.1.1 z.1.2 z.2)
    (encProd (encProd RuntimeInputV9.inputEnc routeEnc) encUnary) encBool := by
  let I := RuntimeInputV9.inputEnc
  let x := id' (encIn := encProd (encProd I routeEnc) encUnary)
  let q := fst (encProd (encProd I routeEnc) encUnary) RuntimeEuler.arcEnc
  let a := snd (encProd (encProd I routeEnc) encUnary) RuntimeEuler.arcEnc
  have test := anyWithInput (test := fun (z : (RuntimeInputV9.Input × Route) × ℕ) (a : Arc) => decide (a.2 = z.2)) (fst _ _).snd' (a.snd'.decide_eq' q.snd')
  exact bool_or.comp ((x.snd'.decide_eq' (RuntimeInputV9.root_time.comp x.fst'.fst')).prod test)

theorem visitMask_time : ComputableInPolyTime
    (fun z : RuntimeInputV9.Input × Route => visitMask z.1 z.2) (encProd RuntimeInputV9.inputEnc routeEnc) maskEnc :=
  listTabulate (RuntimeInputV9.n_time.comp (fst _ _)) visit_time

def decodeRoute (p : RuntimeInputV9.Input) (w : Counts) : Route :=
  RuntimeEuler.decode ((RuntimeInputV9.rawNet p,w),(RuntimeInputV9.root p,w.sum))

theorem decodeRoute_time : ComputableInPolyTime
    (fun z : RuntimeInputV9.Input × Counts => decodeRoute z.1 z.2) (encProd RuntimeInputV9.inputEnc countsEnc) routeEnc := by
  let p := fst RuntimeInputV9.inputEnc countsEnc
  let w := snd RuntimeInputV9.inputEnc countsEnc
  exact RuntimeEuler.decode_time.comp ((RuntimeInputV9.rawNet_time.comp p |>.prod w).prod
    ((RuntimeInputV9.root_time.comp p).prod (unary_sum.comp w)))

def decodeResult (k : ℕ) (p : Input) (q : Output) : Output :=
  let w := decodeCounts k (p,(q.2.1,q.2.2.1))
  let route := decodeRoute p.1 w
  (q.1,(visitMask p.1 route,(w,route)))

theorem decodeResult_time (k : ℕ) : ComputableInPolyTime
    (fun z : Input × Output => decodeResult k z.1 z.2) (encProd inputEnc outputEnc) outputEnc := by
  let p := fst inputEnc outputEnc
  let q := snd inputEnc outputEnc
  have w := (decodeCounts_time k).comp (p.prod (q.snd'.fst'.prod q.snd'.snd'.fst'))
  have route := decodeRoute_time.comp (p.fst'.prod w)
  exact q.fst'.prod ((visitMask_time.comp (p.fst'.prod route)).prod (w.prod route))

def runWith (k : ℕ) (A : RuntimeInputV9.Input → Output) (p : Input) : Output :=
  decodeResult k p (A (split k p))

theorem runWith_time (k : ℕ) {A : RuntimeInputV9.Input → Output}
    (hA : ComputableInPolyTime A RuntimeInputV9.inputEnc outputEnc) : ComputableInPolyTime (runWith k A) inputEnc outputEnc :=
  (decodeResult_time k).comp (id'.prod (hA.comp (split_time k)))

#print axioms split_time
#print axioms runWith_time
end PCTSP.RuntimeMixed
