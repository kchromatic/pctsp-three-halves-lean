module

public import Mathlib.Data.List.GetD
public import PCTSP.RuntimeMultiPortTapeV11
public import PCTSP.RuntimeMultiPortLabelsV11

@[expose] public section

/-! Exact correspondence of live packed entries and compact star labels.
The binary caps are clamped to the common polynomial stride before the
native tape is allocated. -/
namespace PCTSP.RuntimeMultiPortTape
open Finset Model WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open RuntimeMultiPortLabels (AV AE offset portVal edgeIndex stride_inj stride_lt)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ}
variable (g : Graph V E) (Y : Finset V) (v : V ≃ Fin nv) (k : E ≃ Fin ne)
variable (Bs : List (Finset V)) (c z : E → ℚ) (q : Finset V → ℕ)
variable (hn : Bs.Nodup) (hb : Contraction.Blocks Bs.toFinset)
local notation "raw" => (RuntimeCompactTape.pack g Y v k Bs c z,Bs.map fun C => (q C : ℚ))
local notation "B" => Bs.toFinset
local notation "G" => TwinStep.contract g B
local notation "W" => (2*(ne+1))
def ports (q : Finset V → ℕ) (Bs : List (Finset V)) (ne : ℕ) (C : Finset V) :=
  if C ∈ Bs then RuntimeMultiPortCap.clip ne (q C) else 1
local notation "p" => (ports q Bs ne)

@[simp] theorem n_pack : n raw = nv := rfl
@[simp] theorem m_pack : m raw = ne := by simp [m]
@[simp] theorem b_pack : b raw = Bs.length := by simp [b]
@[simp] theorem P_pack : P raw = W := by simp [P]
@[simp] theorem vertexCount_pack : vertexCount raw = nv+(W+1)*Bs.length := by simp [vertexCount]
theorem ports_le (C : Finset V) : p C ≤ W := by
  by_cases h : C ∈ Bs
  · exact (show RuntimeMultiPortCap.clip ne (q C) ≤ W from RuntimeMultiPortCap.upper _ _) |> (by simpa [ports,h] using ·)
  · simp [ports,h]; omega

theorem cap_pack (j : Fin Bs.length) : cap raw j.val = p Bs[j.val] := by
  unfold cap
  rw [P_pack]
  have hj : j.val < (Bs.map (fun C => (q C : ℚ))).length := by simpa using j.isLt
  rw [List.getD_eq_getElem _ _ hj,List.getElem_map]
  rw [RuntimeMultiPortCap.count_range]
  simp [ports,List.getElem_mem j.isLt,RuntimeMultiPortCap.clip]

theorem center_pack (C : Finset V) (hC : C ∈ Bs) :
    center raw (Bs.idxOf C) = portVal v Bs p W (MultiPortV6.center p C) := by
  simp [center,RuntimeMultiPortLabels.portVal,MultiPortV6.center,hC,offset]

include hn hb in
theorem count_pack (u : V) : count raw (v u).val = p (Contraction.block B u) := by
  by_cases hu : Contraction.Uncovered B u
  · have hn' : ({u} : Finset V) ∉ Bs := fun h => hu _ (List.mem_toFinset.mpr h) (mem_singleton_self _)
    simp [count,owner,RuntimeCompactTape.owner_none g Y v k Bs c z u hu,TwinStep.fixed hu,ports,hn']
  · unfold Contraction.Uncovered at hu
    push Not at hu
    obtain ⟨C,hC,hCu⟩ := hu
    have hc : C ∈ Bs := List.mem_toFinset.mp hC
    let j : Fin Bs.length := ⟨Bs.idxOf C,List.idxOf_lt_length_iff.mpr hc⟩
    have hj : Bs[j.val] = C := List.getElem_idxOf j.isLt
    have hm : u ∈ Bs[j.val] := hj ▸ hCu
    rw [count,owner,RuntimeCompactTape.owner_some g Y v k Bs c z hn hb u j hm,TwinStep.exact_block hb hC hCu]
    simpa [hj] using cap_pack g Y v k Bs c z q j

include hn hb in
theorem port_pack (u : V) (i : Fin (p (Contraction.block B u))) :
    port raw (v u).val i.val = portVal v Bs p W (MultiPortV6.port p B (Contraction.block B u) i) := by
  by_cases hu : Contraction.Uncovered B u
  · have hnot : Contraction.block B u ∉ B := by rw [TwinStep.fixed hu]; exact fun h => hu _ h (mem_singleton_self _)
    rw [MultiPortV6.port,if_neg hnot]
    have he : MultiPortV6.center p (Contraction.block B u) = MultiPortV6.center p {u} :=
      congrArg (MultiPortV6.center p) (TwinStep.fixed hu)
    rw [he]
    simp [port,owner,RuntimeCompactTape.owner_none g Y v k Bs c z u hu,
      RuntimeMultiPortLabels.portVal_free v Bs p W u hu]
  · unfold Contraction.Uncovered at hu
    push Not at hu
    obtain ⟨C,hC,hCu⟩ := hu
    have hc : C ∈ Bs := List.mem_toFinset.mp hC
    let j : Fin Bs.length := ⟨Bs.idxOf C,List.idxOf_lt_length_iff.mpr hc⟩
    have hj : Bs[j.val] = C := List.getElem_idxOf j.isLt
    have hm : u ∈ Bs[j.val] := hj ▸ hCu
    rw [port,owner,RuntimeCompactTape.owner_some g Y v k Bs c z hn hb u j hm]
    have hblock : Contraction.block B u = C := TwinStep.exact_block hb hC hCu
    have hC' : Contraction.block B u ∈ B := hblock ▸ hC
    have hc' : Contraction.block B u ∈ Bs := hblock ▸ hc
    rw [MultiPortV6.port,if_pos hC']
    simp only [MultiPortV6.leaf,RuntimeMultiPortLabels.portVal,hc',if_true,offset,Option.elim_some,
      center,n_pack,P_pack,j]
    rw [show Bs.idxOf (Contraction.block B u) = Bs.idxOf C from congrArg Bs.idxOf hblock]
    omega

include hn hb in
theorem blockCenter_pack (u : V) :
    blockCenter raw (v u).val = portVal v Bs p W (MultiPortV6.center p (Contraction.block B u)) := by
  by_cases hu : Contraction.Uncovered B u
  · simp [blockCenter,owner,RuntimeCompactTape.owner_none g Y v k Bs c z u hu,TwinStep.fixed hu,
      RuntimeMultiPortLabels.portVal_free v Bs p W u hu]
  · unfold Contraction.Uncovered at hu
    push Not at hu
    obtain ⟨C,hC,hCu⟩ := hu
    have hc : C ∈ Bs := List.mem_toFinset.mp hC
    let j : Fin Bs.length := ⟨Bs.idxOf C,List.idxOf_lt_length_iff.mpr hc⟩
    have hj : Bs[j.val] = C := List.getElem_idxOf j.isLt
    have hm : u ∈ Bs[j.val] := hj ▸ hCu
    rw [blockCenter,owner,RuntimeCompactTape.owner_some g Y v k Bs c z hn hb u j hm,TwinStep.exact_block hb hC hCu]
    exact center_pack g Y v k Bs c z q C hc

include hn hb in
theorem blockCenter_iff (u w : V) :
    blockCenter raw (v u).val = blockCenter raw (v w).val ↔
      Contraction.block B u = Contraction.block B w := by
  rw [blockCenter_pack g Y v k Bs c z q hn hb,blockCenter_pack g Y v k Bs c z q hn hb]
  constructor
  · intro h
    let a : AV Bs p := ⟨MultiPortV6.center p (Contraction.block B u),mem_union_left _
      (mem_union_left _ (mem_image.mpr ⟨u,mem_univ _,rfl⟩))⟩
    let d : AV Bs p := ⟨MultiPortV6.center p (Contraction.block B w),mem_union_left _
      (mem_union_left _ (mem_image.mpr ⟨w,mem_univ _,rfl⟩))⟩
    exact congrArg (fun q : AV Bs p => q.val.1)
      (RuntimeMultiPortLabels.portVal_inj v Bs p W (ports_le Bs q) hb (show portVal v Bs p W a.val = portVal v Bs p W d.val from h))
  · intro h; rw [h]

theorem row_div_mod {P i j : ℕ} (hj : j < P) : (P*i+j)/P = i ∧ (P*i+j)%P = j := by
  constructor
  · rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hj,zero_add]
  · simp [Nat.add_mod,Nat.mod_eq_of_lt hj]

include hn hb in
theorem ext_entry (e : E) (i : Fin (p ((G).a e))) (j : Fin (p ((G).b e))) :
    oldEntry raw (k e).val (W*i.val+j.val) =
      let f : MultiPortV6.Edge G p := .inl ⟨e,(i,j)⟩
      ((portVal v Bs p W ((MultiPortV6.graph G p B).a f),portVal v Bs p W ((MultiPortV6.graph G p B).b f)),
        (MultiPortV6.base G p c f,MultiPortV6.split G p B z f)) := by
  have hi := i.isLt.trans_le (ports_le Bs q _)
  have hj := j.isLt.trans_le (ports_le Bs q _)
  obtain ⟨ha,hd⟩ := row_div_mod hj (i := i.val)
  unfold oldEntry
  simp only [RuntimeCompactTape.record_pack,P_pack,ha,hd,count_pack g Y v k Bs c z q hn hb]
  have ha' : i.val < p (Contraction.block B (g.a e)) := i.isLt
  have hd' : j.val < p (Contraction.block B (g.b e)) := j.isLt
  simp [ha',hd',port_pack g Y v k Bs c z q hn hb,RuntimeCompactTape.cost_pack,RuntimeCompactTape.frac_pack,
    blockCenter_iff g Y v k Bs c z q hn hb,MultiPortV6.base,MultiPortV6.split,MultiPortV6.graph,TwinStep.contract,Nat.cast_mul]
  refine ⟨⟨port_pack g Y v k Bs c z q hn hb (g.a e) i,
    port_pack g Y v k Bs c z q hn hb (g.b e) j⟩,?_⟩
  have hc := RuntimeCompactTape.cost_pack g Y v k Bs c z e
  have hz := RuntimeCompactTape.frac_pack g Y v k Bs c z e
  have hz' : (RuntimeCompactTape.pack g Y v k Bs c z).2.2.2[(k e).val]?.getD 0 = z e := by simpa using hz
  rw [hz']
  exact ⟨by simpa using hc,rfl⟩

include hb in
theorem spoke_entry (C : Finset V) (hC : C ∈ Bs) (i : Fin (p C)) :
    spokeEntry raw (Bs.idxOf C) i.val =
      let f : MultiPortV6.Edge G p := .inr ⟨C,i⟩
      ((portVal v Bs p W ((MultiPortV6.graph G p B).a f),portVal v Bs p W ((MultiPortV6.graph G p B).b f)),
        (MultiPortV6.base G p c f,MultiPortV6.split G p B z f)) := by
  let j : Fin Bs.length := ⟨Bs.idxOf C,List.idxOf_lt_length_iff.mpr hC⟩
  have hj : Bs[j.val] = C := List.getElem_idxOf j.isLt
  have hcap : cap raw (Bs.idxOf C) = p C := by simpa [j,hj] using cap_pack g Y v k Bs c z q j
  have hc : RuntimeCompactTape.cutMass raw.1 (Bs.idxOf C) = mass z (g.cut C) := by
    simpa [j,hj] using RuntimeCompactTape.mass_pack g Y v k Bs c z j
  have hC' := List.mem_toFinset.mpr hC
  unfold spokeEntry
  rw [hcap,show decide (i.val < p C) = true from decide_eq_true i.isLt,hc]
  rw [if_pos rfl]
  simp only [MultiPortV6.graph,Sum.elim_inr,MultiPortV6.leaf,MultiPortV6.center,MultiPortV6.base,MultiPortV6.split,
    RuntimeMultiPortLabels.portVal,center,n_pack,P_pack,offset,Option.elim_some,Option.elim_none,hC,hC',if_true]
  rw [TwinStep.pull_cut,TwinStep.pull_block hb hC']
  congr 2 <;> omega

section Stride
theorem flat_length {A D : Type} (L : List A) (f : A → List D) (s : ℕ)
    (hf : ∀ a, (f a).length = s) : (L.flatMap f).length = s*L.length := by
  induction L with
  | nil => simp
  | cons a L ih => simp [hf,ih,Nat.mul_succ,Nat.add_comm]

theorem flat_getD {A D : Type} (L : List A) (f : A → List D) (s : ℕ)
    (hf : ∀ a, (f a).length = s) (d : D) (i : ℕ) (hi : i < L.length)
    (j : ℕ) (hj : j < s) :
    (L.flatMap f).getD (s*i+j) d = (f L[i]).getD j d := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons,Nat.mul_zero,zero_add,List.getElem_cons_zero]
      exact List.getD_append _ _ _ _ (by rw [hf]; exact hj)
    | succ i =>
      simp only [List.flatMap_cons,List.getElem_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by rw [hf,Nat.mul_succ]; omega),hf]
      have he : s*(i+1)+j-s = s*i+j := by rw [Nat.mul_succ]; omega
      rw [he]
      exact ih i (by simpa using hi)
end Stride

theorem entries_length (a : Input) : (entries a).length = (P a*P a)*m a + P a*b a := by
  unfold entries
  rw [List.length_append,flat_length _ _ (P a*P a) (fun _ => by simp),flat_length _ _ (P a) (fun _ => by simp)]
  simp

theorem old_get (a : Input) (i : ℕ) (hi : i < m a) (j : ℕ) (hj : j < P a*P a) :
    (entries a).getD ((P a*P a)*i+j) ((0,0),(0,0)) = oldEntry a i j := by
  unfold entries
  rw [List.getD_append _ _ _ _ (by rw [flat_length _ _ (P a*P a) (fun _ => by simp),List.length_range]; exact stride_lt hj hi)]
  have he := flat_getD (List.range (m a)) (fun e => (List.range (P a*P a)).map (oldEntry a e))
    (P a*P a) (fun _ => by simp) ((0,0),(0,0)) i (by simpa using hi) j hj
  rw [he]
  simp [hi,hj]

theorem spoke_get (a : Input) (i : ℕ) (hi : i < b a) (j : ℕ) (hj : j < P a) :
    (entries a).getD ((P a*P a)*m a + P a*i+j) ((0,0),(0,0)) = spokeEntry a i j := by
  unfold entries
  rw [List.getD_append_right _ _ _ _ (by rw [flat_length _ _ (P a*P a) (fun _ => by simp),List.length_range]; omega)]
  rw [flat_length _ _ (P a*P a) (fun _ => by simp),List.length_range]
  have he : (P a*P a)*m a + P a*i+j-(P a*P a)*m a = P a*i+j := by omega
  rw [he,flat_getD _ _ _ (fun _ => by simp) _ i (by simpa using hi) j hj]
  simp [hi,hj]

include hn hb in
theorem live_entry (e : AE Bs g p) :
    (entries raw).getD (edgeIndex k Bs g p W e) ((0,0),(0,0)) =
      ((portVal v Bs p W ((MultiPortV6.graph G p B).a e.val),portVal v Bs p W ((MultiPortV6.graph G p B).b e.val)),
        (MultiPortV6.base G p c e.val,MultiPortV6.split G p B z e.val)) := by
  obtain ⟨e,he⟩ := e
  cases e with
  | inl t =>
    obtain ⟨e,i,j⟩ := t
    have hi := i.isLt.trans_le (ports_le Bs q _)
    have hj := j.isLt.trans_le (ports_le Bs q _)
    have hr := stride_lt hj hi
    simp only [edgeIndex]
    rw [show W*W*(k e).val + W*i.val+j.val = W*W*(k e).val+(W*i.val+j.val) by omega]
    rw [← P_pack g Y v k Bs c z q, old_get _ _ (by simp) _ (by simpa using hr)]
    rw [P_pack]
    exact ext_entry g Y v k Bs c z q hn hb e i j
  | inr s =>
    obtain ⟨C,i⟩ := s
    have hC : C ∈ Bs := by simpa [CompactMultiPort.liveEdges] using he
    have hi := i.isLt.trans_le (ports_le Bs q _)
    simp only [edgeIndex]
    have he' := spoke_get raw (Bs.idxOf C) (by simpa using List.idxOf_lt_length_iff.mpr hC) i.val (by simpa using hi)
    rw [P_pack,m_pack] at he'
    rw [he']
    exact spoke_entry g Y v k Bs c z q hb C hC i

include hn hb in
theorem padded_entry (r : ℕ) (hr : r < (W*W)*ne+W*Bs.length)
    (hpad : ∀ e : AE Bs g p, edgeIndex k Bs g p W e ≠ r) :
    (entries raw).getD r ((0,0),(0,0)) = ((0,0),(0,0)) := by
  by_cases h : r < (W*W)*ne
  · let i := r/(W*W)
    let j := r%(W*W)
    have hi : i < ne := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa [Nat.mul_comm] using h)
    have hj : j < W*W := Nat.mod_lt _ (by positivity)
    have hr' : r = (W*W)*i+j := by dsimp [i,j]; have hh := Nat.mod_add_div r (W*W); omega
    let e := k.symm ⟨i,hi⟩
    have he : (k e).val = i := by simp [e]
    let a := j/W
    let d := j%W
    have hd : d < W := Nat.mod_lt _ (by positivity)
    have hsplit : j = W*a+d := by dsimp [a,d]; have hh := Nat.mod_add_div j W; omega
    have bad : ¬ (a < p ((G).a e) ∧ d < p ((G).b e)) := by
      intro hh
      let f : MultiPortV6.Edge G p := .inl ⟨e,⟨a,hh.1⟩,⟨d,hh.2⟩⟩
      let ee : AE Bs g p := ⟨f,by simp [f,CompactMultiPort.liveEdges]⟩
      apply hpad ee
      change W*W*(k e).val+W*a+d = r
      rw [hr',he,hsplit]
      omega
    have he' := old_get raw i (by simpa using hi) j (by simpa using hj)
    rw [P_pack] at he'
    rw [hr',he',← he]
    unfold oldEntry
    simp only [RuntimeCompactTape.record_pack,P_pack,count_pack g Y v k Bs c z q hn hb]
    have hbad : (decide (j / W < p (Contraction.block B (g.a e))) &&
      decide (j % W < p (Contraction.block B (g.b e)))) = false := by
      simp only [Bool.and_eq_false_iff,decide_eq_false_iff_not]
      exact not_and_or.mp bad
    rw [hbad]
    rfl
  · let t := r-(W*W)*ne
    let i := t/W
    let j := t%W
    have ht : t < W*Bs.length := by dsimp [t]; omega
    have hi : i < Bs.length := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa [Nat.mul_comm] using ht)
    have hj : j < W := Nat.mod_lt _ (by positivity)
    have hr' : r = (W*W)*ne+W*i+j := by have hh := Nat.mod_add_div t W; dsimp [i,j]; dsimp [t] at *; omega
    let C := Bs[i]
    have hC : C ∈ Bs := List.getElem_mem hi
    have hidx : Bs.idxOf C = i := List.get_idxOf hn ⟨i,hi⟩
    have bad : ¬ j < p C := by
      intro hh
      let f : MultiPortV6.Edge G p := .inr ⟨C,⟨j,hh⟩⟩
      let ee : AE Bs g p := ⟨f,by simp [f,CompactMultiPort.liveEdges,hC]⟩
      apply hpad ee
      change (W*W)*ne+W*Bs.idxOf C+j = r
      rw [hidx,hr']
    have he' := spoke_get raw i (by simpa using hi) j (by simpa using hj)
    rw [P_pack,m_pack] at he'
    rw [hr',he']
    unfold spokeEntry
    rw [cap_pack g Y v k Bs c z q ⟨i,hi⟩]
    simp [C,bad]

include hb in
theorem activeLeaf_live (a : AV Bs p) :
    activeLeaf raw (portVal v Bs p W a.val) = decide (a.val ∈ MultiPortV6.leaves p B) := by
  rcases RuntimeMultiPortLabels.live_cases Bs p hb a with ha|⟨u,he,hu⟩
  · obtain ⟨⟨C,o⟩,ha'⟩ := a
    change C ∈ Bs at ha
    rw [RuntimeMultiPortLabels.portVal_block v Bs p W C o ha]
    have hj : Bs.idxOf C < Bs.length := List.idxOf_lt_length_iff.mpr ha
    have hOff := RuntimeMultiPortLabels.offset_lt (ports_le Bs q C) o
    have hl := stride_lt hOff hj
    have hn' : nv ≤ nv+(W+1)*Bs.idxOf C+offset o := by omega
    have hlt : nv+(W+1)*Bs.idxOf C+offset o < nv+(W+1)*Bs.length := by omega
    have hsub : nv+(W+1)*Bs.idxOf C+offset o-nv = (W+1)*Bs.idxOf C+offset o := by omega
    obtain ⟨hdiv,hmod⟩ := row_div_mod hOff (i:=Bs.idxOf C)
    let j : Fin Bs.length := ⟨Bs.idxOf C,hj⟩
    have hC : Bs[j.val] = C := List.getElem_idxOf j.isLt
    have hc : cap raw (Bs.idxOf C) = p C := by simpa [j,hC] using cap_pack g Y v k Bs c z q j
    unfold activeLeaf
    simp only [n_pack,vertexCount_pack,hn',hlt,decide_true,Bool.true_and,if_pos rfl,leafIndex,blockIndex,P_pack,hsub,hdiv,hmod,hc]
    cases o with
    | none => simp [offset,MultiPortV6.leaves]
    | some i =>
      have hi : i.val+1 ≤ p C := i.isLt
      simp [offset,hi,MultiPortV6.leaves,ha]
  · rw [he,RuntimeMultiPortLabels.portVal_free v Bs p W u hu]
    simp [activeLeaf,show ¬ nv ≤ (v u).val by omega,MultiPortV6.center_not_leaf]

#print axioms activeLeaf_live
#print axioms ext_entry
#print axioms spoke_entry
#print axioms live_entry
#print axioms padded_entry
end PCTSP.RuntimeMultiPortTape
