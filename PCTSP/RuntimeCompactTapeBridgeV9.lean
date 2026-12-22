module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeCompactTapeSpecV8

@[expose] public section

namespace PCTSP.RuntimeCompactTape
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
open Finset Model WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Turing.MultiTapeTM ComputableInPolyTime

/-- Cancel the four labelled copies of each original edge modulo two. -/
def parityBit (s : Mask) (i : ℕ) : Bool :=
  xor (xor (s.getD (4*i) false) (s.getD (4*i+1) false))
    (xor (s.getD (4*i+2) false) (s.getD (4*i+3) false))

def parityMask (p : Input) (s : Mask) : Mask :=
  (List.range (m p)).map (parityBit s)

def solveProjected (K : RuntimeJoinInput.KBound) (p : Input) : Mask :=
  parityMask p (solve K p)

theorem parityBit_time : ComputableInPolyTime (fun x : Mask × ℕ => parityBit x.1 x.2)
    (encProd maskEnc encUnary) encBool := by
  let s := fst maskEnc encUnary
  let i := unary_mul' (const 4) (snd maskEnc encUnary)
  let a := listGetDWithInput s i false
  let d := listGetDWithInput s (unary_add' i (const 1)) false
  let f := listGetDWithInput s (unary_add' i (const 2)) false
  let h := listGetDWithInput s (unary_add' i (const 3)) false
  exact bool_xor.comp ((bool_xor.comp (a.prod d)).prod (bool_xor.comp (f.prod h)))

theorem parityMask_time : ComputableInPolyTime (fun x : Input × Mask => parityMask x.1 x.2)
    (encProd inputEnc maskEnc) maskEnc := by
  exact listTabulate (m_time.comp (fst _ _))
    (parityBit_time.comp ((fst _ _).snd'.prod (snd _ _)))

theorem solveProjected_time (K : RuntimeJoinInput.KBound) :
    ComputableInPolyTime (solveProjected K) inputEnc maskEnc := by
  have hs : ComputableInPolyTime (solve K) inputEnc maskEnc := RuntimeCompactTape.solve_time K
  have hj : ComputableInPolyTime (fun p : Input => (p,solve K p)) inputEnc
    (encProd inputEnc maskEnc) := (id' (encIn := inputEnc)).prod hs
  change ComputableInPolyTime ((fun x : Input × Mask => parityMask x.1 x.2) ∘
    (fun p : Input => (p,solve K p))) inputEnc maskEnc
  exact parityMask_time.comp hj

@[simp] theorem parityMask_length (p : Input) (s : Mask) :
    (parityMask p s).length = m p := by simp [parityMask]

theorem parityMask_get (p : Input) (s : Mask) (i : ℕ) (hi : i < m p) :
    (parityMask p s).getD i false = parityBit s i := by
  simp [parityMask,hi]

/-- Fixed width flattening is indexed by the original position and copy. -/
theorem quad_length {A D : Type} (l : List A) (f : A → List D)
    (hf : ∀ a, (f a).length = 4) : (l.flatMap f).length = 4*l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [hf,ih,Nat.mul_succ,Nat.add_comm]

theorem quad_getD {A D : Type} (l : List A) (f : A → List D)
    (hf : ∀ a, (f a).length = 4) (d : D) (i : ℕ) (hi : i < l.length)
    (j : ℕ) (hj : j < 4) :
    (l.flatMap f).getD (4*i+j) d = (f l[i]).getD j d := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons,Nat.mul_zero,zero_add,List.getElem_cons_zero]
      exact List.getD_append _ _ _ _ (by rw [hf]; exact hj)
    | succ i =>
      simp only [List.flatMap_cons,List.getElem_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by rw [hf]; omega),hf]
      have he : 4*(i+1)+j-4 = 4*i+j := by omega
      rw [he]
      exact ih i (by simpa using hi)

theorem entries_length (p : Input) : (entries p).length = 4*m p+b p := by
  unfold entries
  rw [List.length_append,quad_length _ _ (fun _ => by simp [pairPorts])]
  simp

theorem entries_old_getD (p : Input) (i : ℕ) (hi : i < m p) (a d : Bool) (x : Entry) :
    (entries p).getD (4*i+2*a.toNat+d.toNat) x = oldEntry p i (a,d) := by
  have hj : 2*a.toNat+d.toNat < 4 := by cases a <;> cases d <;> decide
  unfold entries
  rw [List.getD_append _ _ _ _ (by
    rw [quad_length _ _ (fun _ => by simp [pairPorts]),List.length_range]
    omega)]
  rw [show 4*i+2*a.toNat+d.toNat = 4*i+(2*a.toNat+d.toNat) by omega]
  rw [quad_getD _ _ (fun _ => by simp [pairPorts]) x i (by simpa using hi) _ hj]
  simp only [List.getElem_range]
  cases a <;> cases d <;> rfl

theorem entries_pair_getD (p : Input) (j : ℕ) (hj : j < b p) (x : Entry) :
    (entries p).getD (4*m p+j) x = pairEntry p j := by
  unfold entries
  rw [List.getD_append_right _ _ _ _ (by
    rw [quad_length _ _ (fun _ => by simp [pairPorts]),List.length_range]
    omega),quad_length _ _ (fun _ => by simp [pairPorts]),List.length_range]
  simp [hj]

section Labels
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ}

abbrev AV (Bs : List (Finset V)) := ↥(CompactTwins.livePorts Bs.toFinset)
abbrev AE (Bs : List (Finset V)) := ↥(CompactTwins.liveEdges (E:=E) Bs.toFinset)

def portVal (v : V ≃ Fin nv) (Bs : List (Finset V)) (q : Finset V × Bool) : ℕ :=
  if q.1 ∈ Bs then nv + 2 * Bs.idxOf q.1 + q.2.toNat
  else ∑ u ∈ q.1, (v u).val

theorem live_cases (Bs : List (Finset V)) (hb : Contraction.Blocks Bs.toFinset)
    (q : AV Bs) : q.val.1 ∈ Bs ∨ ∃ u, q.val = ({u},false) ∧ Contraction.Uncovered Bs.toFinset u := by
  obtain ⟨⟨C,j⟩,hq⟩ := q
  have h := hq
  simp only [CompactTwins.livePorts,mem_union,mem_image,mem_univ,true_and,mem_product,
    List.mem_toFinset,Prod.mk.injEq] at h
  rcases h with ⟨u,hC,rfl⟩|hC
  · by_cases hu : Contraction.Uncovered Bs.toFinset u
    · exact Or.inr ⟨u, by change (C,false) = ({u},false); rw [← hC,TwinStep.fixed hu],hu⟩
    · unfold Contraction.Uncovered at hu
      push Not at hu
      obtain ⟨D,hD,hu⟩ := hu
      refine Or.inl ?_
      change C ∈ Bs
      rw [hC.symm.trans (TwinStep.exact_block hb hD hu)]
      exact List.mem_toFinset.mp hD
  · exact Or.inl hC.1

theorem portVal_block (v : V ≃ Fin nv) (Bs : List (Finset V)) (C : Finset V)
    (hC : C ∈ Bs) (j : Bool) :
    portVal v Bs (C,j) = nv + 2 * Bs.idxOf C + j.toNat := by simp [portVal,hC]

theorem portVal_free (v : V ≃ Fin nv) (Bs : List (Finset V)) (u : V)
    (hu : Contraction.Uncovered Bs.toFinset u) :
    portVal v Bs ({u},false) = (v u).val := by
  have hh : ({u} : Finset V) ∉ Bs := fun h => hu _ (List.mem_toFinset.mpr h) (mem_singleton_self _)
  simp [portVal,hh]

theorem portVal_lt (v : V ≃ Fin nv) (Bs : List (Finset V))
    (hb : Contraction.Blocks Bs.toFinset) (q : AV Bs) :
    portVal v Bs q.val < nv + 2*Bs.length := by
  rcases live_cases Bs hb q with h|⟨u,he,hu⟩
  · obtain ⟨⟨C,j⟩,hq⟩ := q
    change C ∈ Bs at h
    have hh : Bs.idxOf C < Bs.length := List.idxOf_lt_length_iff.mpr h
    change portVal v Bs (C,j) < _
    rw [portVal_block v Bs C h j]
    cases j <;> simp [Bool.toNat] <;> omega
  · rw [he,portVal_free v Bs u hu]
    have := (v u).isLt
    omega

theorem portVal_inj (v : V ≃ Fin nv) (Bs : List (Finset V))
    (hb : Contraction.Blocks Bs.toFinset) :
    Function.Injective (fun q : AV Bs => portVal v Bs q.val) := by
  intro a d hh
  change portVal v Bs a.val = portVal v Bs d.val at hh
  rcases live_cases Bs hb a with ha|⟨u,hu,hu'⟩ <;>
    rcases live_cases Bs hb d with hd|⟨w,hw,hw'⟩
  · obtain ⟨⟨C,j⟩,ha'⟩ := a
    obtain ⟨⟨D,l⟩,hd'⟩ := d
    simp only at ha hd hh
    rw [portVal_block v Bs C ha j,portVal_block v Bs D hd l] at hh
    apply Subtype.ext
    have hc : Bs.idxOf C = Bs.idxOf D := by
      cases j <;> cases l <;> simp [Bool.toNat] at hh <;> omega
    have he := (List.idxOf_inj ha).mp hc
    subst D
    have hbool : j = l := by
      cases j <;> cases l <;> simp [Bool.toNat] at hh ⊢
    exact congrArg (Prod.mk C) hbool
  · rw [hw,portVal_free v Bs w hw',portVal_block v Bs a.val.1 ha a.val.2] at hh
    have := (v w).isLt
    omega
  · rw [hu,portVal_free v Bs u hu',portVal_block v Bs d.val.1 hd d.val.2] at hh
    have := (v u).isLt
    omega
  · rw [hu,hw,portVal_free v Bs u hu',portVal_free v Bs w hw'] at hh
    have he := v.injective (Fin.ext hh)
    subst w
    exact Subtype.ext (hu.trans hw.symm)

def portEmb (v : V ≃ Fin nv) (Bs : List (Finset V)) (hb : Contraction.Blocks Bs.toFinset) :
    AV Bs ↪ Fin (nv+2*Bs.length) :=
  ⟨fun q => ⟨portVal v Bs q.val,portVal_lt v Bs hb q⟩,
    fun _a _d h => portVal_inj v Bs hb (congrArg Fin.val h)⟩

def edgeIndex (k : E ≃ Fin ne) (Bs : List (Finset V)) (e : AE (E:=E) Bs) : ℕ :=
  match e.val with
  | .inl (e,a,d) => 4*(k e).val + 2*a.toNat + d.toNat
  | .inr C => 4*ne+Bs.idxOf C

theorem edgeIndex_lt (k : E ≃ Fin ne) (Bs : List (Finset V)) (e : AE (E:=E) Bs) :
    edgeIndex k Bs e < 4*ne+Bs.length := by
  obtain ⟨e,he⟩ := e
  cases e with
  | inl t =>
    obtain ⟨e,a,d⟩ := t
    have := (k e).isLt
    cases a <;> cases d <;> simp [edgeIndex,Bool.toNat] <;> omega
  | inr C =>
    have hC : C ∈ Bs := by simpa [CompactTwins.liveEdges] using he
    have := List.idxOf_lt_length_iff.mpr hC
    simp [edgeIndex]
    omega

theorem edgeIndex_inj (k : E ≃ Fin ne) (Bs : List (Finset V)) :
    Function.Injective (edgeIndex k Bs) := by
  intro a d hh
  obtain ⟨a,ha⟩ := a
  obtain ⟨d,hd⟩ := d
  cases a with
  | inl a =>
    obtain ⟨e,j,l⟩ := a
    have he := (k e).isLt
    cases d with
    | inl d =>
      obtain ⟨e',j',l'⟩ := d
      have h : (k e).val = (k e').val := by
        cases j <;> cases l <;> cases j' <;> cases l' <;>
          simp [edgeIndex,Bool.toNat] at hh <;> omega
      have h' := k.injective (Fin.ext h)
      subst e'
      apply Subtype.ext
      cases j <;> cases l <;> cases j' <;> cases l' <;>
        simp [edgeIndex,Bool.toNat] at hh ⊢ <;> omega
    | inr D =>
      cases j <;> cases l <;> simp [edgeIndex,Bool.toNat] at hh <;> omega
  | inr C =>
    cases d with
    | inl d =>
      obtain ⟨e,j,l⟩ := d
      have he := (k e).isLt
      cases j <;> cases l <;> simp [edgeIndex,Bool.toNat] at hh <;> omega
    | inr D =>
      have hC : C ∈ Bs := by simpa [CompactTwins.liveEdges] using ha
      have h : Bs.idxOf C = Bs.idxOf D := by simp [edgeIndex] at hh; exact hh
      exact Subtype.ext (congrArg Sum.inr ((List.idxOf_inj hC).mp h))

noncomputable def edgeLab (k : E ≃ Fin ne) (Bs : List (Finset V)) (hn : Bs.Nodup) :
    AE (E:=E) Bs ≃ Fin (4*ne+Bs.length) := by
  let f : AE (E:=E) Bs → Fin (4*ne+Bs.length) := fun e => ⟨edgeIndex k Bs e,edgeIndex_lt k Bs e⟩
  have hf : Function.Injective f := fun _ _ h => edgeIndex_inj k Bs (congrArg Fin.val h)
  have hc : Fintype.card (AE (E:=E) Bs) = Fintype.card (Fin (4*ne+Bs.length)) := by
    rw [Fintype.card_coe,CompactTwins.edges_count,Fintype.card_fin,
      List.toFinset_card_of_nodup hn,(Fintype.card_congr k).trans (Fintype.card_fin _)]
  exact Equiv.ofBijective f ⟨hf,(Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hc⟩ |>.2⟩

@[simp] theorem edgeLab_val (k : E ≃ Fin ne) (Bs : List (Finset V)) (hn : Bs.Nodup)
    (e : AE (E:=E) Bs) : (edgeLab k Bs hn e).val = edgeIndex k Bs e := rfl

section PackedProof
variable (g : Graph V E) (Y : Finset V) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
  (Bs : List (Finset V)) (c z : E → ℚ) (hn : Bs.Nodup) (hb : Contraction.Blocks Bs.toFinset)
local notation "p" => pack g Y v k Bs c z
local notation "B" => Bs.toFinset
include hn hb

theorem port_correct (u : V) (s : Bool) :
    port p (v u).val s = portVal v Bs (Twins.port B (Contraction.block B u) s) := by
  by_cases hu : Contraction.Uncovered B u
  · have hnot : ({u} : Finset V) ∉ B := fun h => hu _ h (mem_singleton_self _)
    rw [port_none g Y v k Bs c z u s hu,TwinStep.fixed hu]
    simp [Twins.port,hnot,portVal_free v Bs u hu]
  · unfold Contraction.Uncovered at hu
    push Not at hu
    obtain ⟨C,hC,hCu⟩ := hu
    have hc : C ∈ Bs := List.mem_toFinset.mp hC
    let j : Fin Bs.length := ⟨Bs.idxOf C,List.idxOf_lt_length_iff.mpr hc⟩
    have hj : Bs[j.val] = C := List.getElem_idxOf j.isLt
    have hm : u ∈ Bs[j.val] := hj ▸ hCu
    rw [port_some g Y v k Bs c z hn hb u j hm s,TwinStep.exact_block hb hC hCu]
    simp [Twins.port,hC,portVal_block v Bs C hc,j]

theorem port_same_iff (u w : V) :
    port p (v u).val false = port p (v w).val false ↔
      Contraction.block B u = Contraction.block B w := by
  rw [port_correct g Y v k Bs c z hn hb,port_correct g Y v k Bs c z hn hb]
  constructor
  · intro h
    let a : AV Bs := ⟨Twins.port B (Contraction.block B u) false,CompactTwins.port_mem B u false⟩
    let d : AV Bs := ⟨Twins.port B (Contraction.block B w) false,CompactTwins.port_mem B w false⟩
    exact congrArg (fun q : AV Bs => q.val.1) (portVal_inj v Bs hb (show portVal v Bs a.val = portVal v Bs d.val from h))
  · intro h
    rw [h]

theorem oldEntry_correct (e : E) (a d : Bool) :
    let ee : AE (E:=E) Bs := ⟨.inl (e,a,d),mem_union_left _
      (mem_image.mpr ⟨(e,a,d),mem_univ _,rfl⟩)⟩
    oldEntry p (k e).val (a,d) =
      (((portEmb v Bs hb (CompactTwins.graph g B |>.a ee)).val,
        (portEmb v Bs hb (CompactTwins.graph g B |>.b ee)).val),
        (Twins.base (Finset V) c ee.val,CompactTwins.splitVector g B z ee)) := by
  dsimp only
  unfold oldEntry
  simp only [record_pack,cost_pack,frac_pack,port_correct g Y v k Bs c z hn hb,
    portEmb,CompactTwins.graph,Compact.restrict,Twins.graph,TwinStep.contract,Function.comp_apply,
    Twins.base,CompactTwins.splitVector,Twins.split,Sum.elim_inl]
  congr 2
  have hh := port_same_iff g Y v k Bs c z hn hb (g.a e) (g.b e)
  rw [port_correct g Y v k Bs c z hn hb,port_correct g Y v k Bs c z hn hb] at hh
  by_cases he : Contraction.block B (g.a e) = Contraction.block B (g.b e) <;> simp [hh,he]

theorem pairEntry_correct (j : Fin Bs.length) :
    let C := Bs[j.val]
    let hC : C ∈ B := List.mem_toFinset.mpr (List.getElem_mem j.isLt)
    let ee : AE (E:=E) Bs := ⟨.inr C,mem_union_right _
      (mem_image.mpr ⟨C,hC,rfl⟩)⟩
    pairEntry p j.val =
      (((portEmb v Bs hb (CompactTwins.graph g B |>.a ee)).val,
        (portEmb v Bs hb (CompactTwins.graph g B |>.b ee)).val),
        (Twins.base (Finset V) c ee.val,CompactTwins.splitVector g B z ee)) := by
  dsimp only
  have hC : Bs[j.val] ∈ Bs := List.getElem_mem j.isLt
  have hCB : Bs[j.val] ∈ B := List.mem_toFinset.mpr hC
  have hi : Bs.idxOf Bs[j.val] = j.val := List.get_idxOf hn j
  simp [pairEntry,n_pack,portEmb,CompactTwins.graph,Compact.restrict,Twins.graph,
    Twins.base,CompactTwins.splitVector,Twins.split,portVal,hC,hi,mass_pack,
    TwinStep.pull_cut,TwinStep.pull_block hb hCB,Bool.toNat]

def expectedEntry (e : AE (E:=E) Bs) : Entry :=
  (((portEmb v Bs hb (CompactTwins.graph g B |>.a e)).val,
    (portEmb v Bs hb (CompactTwins.graph g B |>.b e)).val),
    (Twins.base (Finset V) c e.val,CompactTwins.splitVector g B z e))

theorem entries_get (e : AE (E:=E) Bs) (x : Entry) :
    (entries p).getD (edgeIndex k Bs e) x = expectedEntry g v Bs c z hb e := by
  obtain ⟨e,he⟩ := e
  cases e with
  | inl t =>
    obtain ⟨e,a,d⟩ := t
    rw [show edgeIndex k Bs ⟨.inl (e,a,d),he⟩ = 4*(k e).val+2*a.toNat+d.toNat from rfl,
      entries_old_getD _ _ (by simp)]
    exact oldEntry_correct g Y v k Bs c z hn hb e a d
  | inr C =>
    have hC : C ∈ Bs := by simpa [CompactTwins.liveEdges] using he
    let j : Fin Bs.length := ⟨Bs.idxOf C,List.idxOf_lt_length_iff.mpr hC⟩
    have hj : Bs[j.val] = C := List.getElem_idxOf j.isLt
    have hi : j.val < b p := by simp
    change (entries p).getD (4*ne+j.val) x = _
    have hget := entries_pair_getD p j.val hi x
    rw [m_pack] at hget
    rw [hget]
    have hp := pairEntry_correct g Y v k Bs c z hn hb j
    change pairEntry p j.val = expectedEntry g v Bs c z hb ⟨.inr Bs[j.val],_⟩ at hp
    convert hp using 2
    exact Subtype.ext (congrArg Sum.inr hj.symm)

theorem entries_eq :
    entries p = List.ofFn (fun j => expectedEntry g v Bs c z hb ((edgeLab k Bs hn).symm j)) := by
  apply List.ext_getElem
  · simp [entries_length]
  · intro j hj hj'
    simp only [List.getElem_ofFn]
    let i : Fin (4*ne+Bs.length) := ⟨j,by simpa using hj'⟩
    let e := (edgeLab k Bs hn).symm i
    have he : edgeIndex k Bs e = j := by
      change (edgeLab k Bs hn e).val = j
      simp [e,i]
    have h := entries_get g Y v k Bs c z hn hb e ((0,0),(0,0))
    rw [he,List.getD_eq_getElem _ _ hj] at h
    exact h

theorem toll_eq : toll p = RuntimeCompactJoin.toll g B z c := by
  unfold toll RuntimeCompactJoin.toll
  rw [entries_eq g Y v k Bs c z hn hb]
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def,expectedEntry]
  congr 1
  symm
  exact Fintype.sum_equiv (edgeLab k Bs hn)
    (fun e => Twins.base (Finset V) c e.val * CompactTwins.splitVector g B z e) _
    (by intro e; simp)

omit hn in
theorem portVal_isBlock (q : AV Bs) :
    nv ≤ portVal v Bs q.val ↔ q.val.1 ∈ B := by
  rcases live_cases Bs hb q with h|⟨u,he,hu⟩
  · have hh := List.mem_toFinset.mpr h
    have he : portVal v Bs q.val = nv + 2 * Bs.idxOf q.val.1 + q.val.2.toNat :=
      portVal_block v Bs q.val.1 h q.val.2
    rw [he]
    simp [hh]
    omega
  · have hh : ({u} : Finset V) ∉ B := fun h => hu _ h (mem_singleton_self _)
    rw [he,portVal_free v Bs u hu]
    simp [hh,not_le.mpr (v u).isLt]

omit hn hb in
theorem surcharge_sum {A : Type} [DecidableEq A] (R : Finset A) (a d : A) (M : ℚ) :
    (∑ q ∈ R, if (a=q ∧ d≠q) ∨ (d=q ∧ a≠q) then M else 0) =
      if a=d then 0 else (if a∈R then M else 0)+(if d∈R then M else 0) := by
  by_cases h : a=d
  · subst d
    simp
  · rw [ite_eq_right h]
    calc
      _ = ∑ q ∈ R, ((if a=q then M else 0)+(if d=q then M else 0)) := by
        apply sum_congr rfl
        intro q _
        by_cases ha : a=q <;> by_cases hd : d=q <;> simp [ha,hd] at *
      _ = _ := by
        rw [sum_add_distrib]
        simp

theorem marked_eq (e : AE (E:=E) Bs) :
    marked p (expectedEntry g v Bs c z hb e) = CompactTwins.markedCost g B z c e := by
  rw [← RuntimeCompactJoin.fastMarked_spec]
  let a := (CompactTwins.graph g B).a e
  let d := (CompactTwins.graph g B).b e
  change Twins.base (Finset V) c e.val + (if portVal v Bs a.val = portVal v Bs d.val then 0 else
    (if n p ≤ portVal v Bs a.val then toll p else 0) +
    (if n p ≤ portVal v Bs d.val then toll p else 0)) =
    Twins.base (Finset V) c e.val +
    ∑ q ∈ B ×ˢ (univ : Finset Bool), if (a.val = q ∧ d.val ≠ q) ∨ (d.val = q ∧ a.val ≠ q)
      then RuntimeCompactJoin.toll g B z c else 0
  rw [surcharge_sum, toll_eq g Y v k Bs c z hn hb,n_pack]
  have h : portVal v Bs a.val = portVal v Bs d.val ↔ a.val = d.val :=
    ⟨fun h => congrArg Subtype.val (portVal_inj v Bs hb h),fun h => congrArg (portVal v Bs) h⟩
  simp [h,portVal_isBlock v Bs hb a,portVal_isBlock v Bs hb d]

omit hn hb in
/-- Four-copy cancellation agrees with the parity projection in the
mathematical split graph, including parallel copies and loops. -/
theorem parity_four (a d f h : Bool) :
    xor (xor a d) (xor f h) = decide ((a.toNat+d.toNat+f.toNat+h.toNat)%2=1) := by
  cases a <;> cases d <;> cases f <;> cases h <;> decide

def copyEdge (e : E) (a d : Bool) : AE (E:=E) Bs :=
  ⟨.inl (e,a,d),mem_union_left _ (mem_image.mpr ⟨(e,a,d),mem_univ _,rfl⟩)⟩

omit hn hb in
theorem mem_copy_image (I : Finset (AE (E:=E) Bs)) (e : E) (a d : Bool) :
    (Sum.inl (e,a,d) : Twins.Edge (Finset V) E) ∈ I.image Subtype.val ↔
      copyEdge Bs e a d ∈ I := by
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := mem_image.mp h
    rwa [Subtype.ext (show q.val = (copyEdge Bs e a d).val from he)] at hq
  · intro h
    exact mem_image.mpr ⟨_,h,rfl⟩

omit hb in
theorem parity_decode (I : Finset (AE (E:=E) Bs)) :
    parityMask p (mask (edgeLab k Bs hn) I) = mask k (CompactTwins.decoded B I) := by
  have hh : ∀ e : E, (parityMask p (mask (edgeLab k Bs hn) I)).getD (k e).val false =
      (mask k (CompactTwins.decoded B I)).getD (k e).val false := by
    intro e
    rw [parityMask_get _ _ _ (by simp),mask_get]
    have hbit (a d : Bool) :
        (mask (edgeLab k Bs hn) I).getD (4*(k e).val+2*a.toNat+d.toNat) false =
          decide (copyEdge Bs e a d ∈ I) :=
      mask_get (edgeLab k Bs hn) I (copyEdge Bs e a d)
    unfold parityBit
    have h0 : (mask (edgeLab k Bs hn) I).getD (4*(k e).val) false =
        decide (copyEdge Bs e false false ∈ I) := hbit false false
    have h1 : (mask (edgeLab k Bs hn) I).getD (4*(k e).val+1) false =
        decide (copyEdge Bs e false true ∈ I) := hbit false true
    have h2 : (mask (edgeLab k Bs hn) I).getD (4*(k e).val+2) false =
        decide (copyEdge Bs e true false ∈ I) := hbit true false
    have h3 : (mask (edgeLab k Bs hn) I).getD (4*(k e).val+3) false =
        decide (copyEdge Bs e true true ∈ I) := hbit true true
    rw [h0,h1,h2,h3,parity_four]
    unfold CompactTwins.decoded Twins.projectParity
    simp only [mem_filter,mem_univ,true_and,Twins.multiplicity,Fintype.sum_prod_type,
      Fintype.sum_bool,mem_copy_image]
    congr 1
    have hnat (P : Prop) [Decidable P] : (decide P).toNat = if P then 1 else 0 := by
      by_cases h : P <;> simp [h]
    simp only [hnat]
    simp only [Nat.add_comm,Nat.add_assoc]
  apply List.ext_getElem
  · simp [mask]
  · intro i hi hj
    have hi' : i < ne := by simpa [mask] using hj
    let j : Fin ne := ⟨i,hi'⟩
    have h := hh (k.symm j)
    simp only [Equiv.apply_symm_apply] at h
    change (parityMask p _).getD i false = (mask k _).getD i false at h
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at h
    exact h

/-- The compiler's network, costs and fractions agree coordinatewise with the
labelled compact graph, enlarged only by isolated unused original vertices.
The terminal mask is handled separately. -/
theorem compile_data :
    compile p =
      (((nv+2*Bs.length,List.ofFn fun i : Fin (4*ne+Bs.length) =>
        let e := (edgeLab k Bs hn).symm i
        (((portEmb v Bs hb (CompactTwins.graph g B |>.a e)).val,
          (portEmb v Bs hb (CompactTwins.graph g B |>.b e)).val),0)),terminals p),
       (RuntimeActiveData.costList (edgeLab k Bs hn) (CompactTwins.markedCost g B z c),
        RuntimeActiveData.costList (edgeLab k Bs hn) (CompactTwins.splitVector g B z))) := by
  unfold compile
  rw [n_pack,b_pack,entries_eq g Y v k Bs c z hn hb]
  simp [List.map_ofFn,Function.comp_def,RuntimeActiveData.costList,expectedEntry]
  funext i
  exact marked_eq g Y v k Bs c z hn hb ((edgeLab k Bs hn).symm i)

end PackedProof
end Labels
end PCTSP.RuntimeCompactTape
