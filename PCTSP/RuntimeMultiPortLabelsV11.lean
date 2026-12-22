module

public import PCTSP.CompactMultiPortV11
public import PCTSP.RuntimeEdgePaddingV11

@[expose] public section

/-! Numeric labels for the rectangular multi-port padding. These labels
are injective on the compact graph even though the conceptual star is
defined over the ambient powerset. -/
namespace PCTSP.RuntimeMultiPortLabels
open Finset Model MultiPortV6
set_option linter.unusedSectionVars false

theorem stride_inj {P i j a b : ℕ} (ha : a < P) (hb : b < P)
    (h : P*i+a = P*j+b) : i = j ∧ a = b := by
  have hr := congrArg (fun x : ℕ => x % P) h
  simp [Nat.add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hr
  have hm : P*i = P*j := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) hm,hr⟩

theorem stride_lt {P i a n : ℕ} (ha : a < P) (hi : i < n) :
    P*i+a < P*n := by
  have hh : P*i+a < P*i+P := by omega
  rw [← Nat.mul_succ] at hh
  exact hh.trans_le (Nat.mul_le_mul_left P hi)

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {nv ne : ℕ}
variable (v : V ≃ Fin nv) (k : E ≃ Fin ne) (Bs : List (Finset V))
variable (g : Graph V E) (p : Finset V → ℕ) (P : ℕ)
local notation "B" => Bs.toFinset
local notation "G" => TwinStep.contract g B
abbrev AV := ↥(CompactMultiPort.livePorts B p)
abbrev AE := ↥(CompactMultiPort.liveEdges G p B)

def offset {n : ℕ} (x : Option (Fin n)) : ℕ := x.elim 0 (fun i => i.val+1)
theorem offset_lt {n P : ℕ} (h : n ≤ P) (o : Option (Fin n)) : offset o < P+1 := by
  cases o with
  | none => simp [offset]
  | some i => have := i.isLt; simp [offset]; omega
theorem offset_inj {n : ℕ} : Function.Injective (@offset n) := by
  intro a b h
  cases a <;> cases b <;> simp [offset] at h ⊢
  exact Fin.ext h

def portVal (q : Vertex p) : ℕ :=
  if q.1 ∈ Bs then nv+(P+1)*Bs.idxOf q.1+offset q.2
  else ∑ u ∈ q.1, (v u).val

theorem live_cases (hb : Contraction.Blocks B) (q : AV Bs p) :
    q.val.1 ∈ Bs ∨ ∃ u, q.val = center p {u} ∧ Contraction.Uncovered B u := by
  obtain ⟨q,hq⟩ := q
  rcases mem_union.mp hq with h|h
  · rcases mem_union.mp h with h|h
    · obtain ⟨u,_,rfl⟩ := mem_image.mp h
      by_cases hu : Contraction.Uncovered B u
      · exact Or.inr ⟨u,congrArg (center p) (TwinStep.fixed hu),hu⟩
      · unfold Contraction.Uncovered at hu
        push Not at hu
        obtain ⟨C,hC,hCu⟩ := hu
        exact Or.inl (by change Contraction.block B u ∈ Bs; rw [TwinStep.exact_block hb hC hCu]; exact List.mem_toFinset.mp hC)
    · obtain ⟨C,hC,rfl⟩ := mem_image.mp h
      exact Or.inl (List.mem_toFinset.mp hC)
  · obtain ⟨C,o⟩ := q
    cases o with
    | none => exact (center_not_leaf C h).elim
    | some i => exact Or.inl (List.mem_toFinset.mp ((leaf_mem C i).mp h))

theorem portVal_block (C : Finset V) (o : Option (Fin (p C))) (h : C ∈ Bs) :
    portVal v Bs p P ⟨C,o⟩ = nv+(P+1)*Bs.idxOf C+offset o := by simp [portVal,h]
theorem portVal_free (u : V) (hu : Contraction.Uncovered B u) :
    portVal v Bs p P (center p {u}) = (v u).val := by
  have hn : ({u} : Finset V) ∉ Bs := fun h => hu _ (List.mem_toFinset.mpr h) (mem_singleton_self _)
  simp [portVal,center,hn]

theorem portVal_lt (hp : ∀ C, p C ≤ P) (hb : Contraction.Blocks B)
    (q : AV Bs p) : portVal v Bs p P q.val < nv+(P+1)*Bs.length := by
  rcases live_cases Bs p hb q with h|⟨u,he,hu⟩
  · obtain ⟨⟨C,o⟩,hq⟩ := q
    change C ∈ Bs at h
    rw [portVal_block v Bs p P C o h]
    have hh := stride_lt (offset_lt (hp C) o) (List.idxOf_lt_length_iff.mpr h)
    omega
  · rw [he,portVal_free v Bs p P u hu]
    have := (v u).isLt
    omega

theorem portVal_inj (hp : ∀ C, p C ≤ P) (hb : Contraction.Blocks B) :
    Function.Injective (fun q : AV Bs p => portVal v Bs p P q.val) := by
  intro a d hh
  rcases live_cases Bs p hb a with ha|⟨u,hu,hu'⟩ <;>
    rcases live_cases Bs p hb d with hd|⟨w,hw,hw'⟩
  · obtain ⟨⟨C,o⟩,ha'⟩ := a
    obtain ⟨⟨D,s⟩,hd'⟩ := d
    change C ∈ Bs at ha
    change D ∈ Bs at hd
    change portVal v Bs p P ⟨C,o⟩ = portVal v Bs p P ⟨D,s⟩ at hh
    rw [portVal_block v Bs p P C o ha,portVal_block v Bs p P D s hd] at hh
    have hh' : (P+1)*Bs.idxOf C+offset o = (P+1)*Bs.idxOf D+offset s := by omega
    obtain ⟨hcd,hos⟩ := stride_inj (offset_lt (hp C) o) (offset_lt (hp D) s) hh'
    have hCD := (List.idxOf_inj ha).mp hcd
    subst D
    exact Subtype.ext (congrArg (fun z : Option (Fin (p C)) => (⟨C,z⟩ : Vertex p)) (offset_inj hos))
  · dsimp only at hh
    rw [hw,portVal_free v Bs p P w hw'] at hh
    obtain ⟨⟨C,o⟩,ha'⟩ := a
    change C ∈ Bs at ha
    rw [portVal_block v Bs p P C o ha] at hh
    have := (v w).isLt
    omega
  · dsimp only at hh
    rw [hu,portVal_free v Bs p P u hu'] at hh
    obtain ⟨⟨D,s⟩,hd'⟩ := d
    change D ∈ Bs at hd
    rw [portVal_block v Bs p P D s hd] at hh
    have := (v u).isLt
    omega
  · change portVal v Bs p P a.val = portVal v Bs p P d.val at hh
    rw [hu,hw,portVal_free v Bs p P u hu',portVal_free v Bs p P w hw'] at hh
    have he := v.injective (Fin.ext hh)
    subst w
    exact Subtype.ext (hu.trans hw.symm)

def portEmb (hp : ∀ C, p C ≤ P) (hb : Contraction.Blocks B) :
    AV Bs p ↪ Fin (nv+(P+1)*Bs.length) :=
  ⟨fun q => ⟨portVal v Bs p P q.val,portVal_lt v Bs p P hp hb q⟩,
    fun _ _ h => portVal_inj v Bs p P hp hb (congrArg Fin.val h)⟩

def edgeIndex (e : AE Bs g p) : ℕ :=
  match e.val with
  | .inl ⟨e,i,j⟩ => (P*P)*(k e).val + P*i.val+j.val
  | .inr ⟨C,i⟩ => (P*P)*ne + P*Bs.idxOf C+i.val

theorem edgeIndex_lt (hp : ∀ C, p C ≤ P)
    (e : AE Bs g p) : edgeIndex k Bs g p P e < (P*P)*ne + P*Bs.length := by
  obtain ⟨e,he⟩ := e
  cases e with
  | inl t =>
    obtain ⟨e,i,j⟩ := t
    have hi : i.val < P := i.isLt.trans_le (hp _)
    have hj : j.val < P := j.isLt.trans_le (hp _)
    have hr := stride_lt hj hi
    have hh := stride_lt hr (k e).isLt
    simp only [edgeIndex]
    omega
  | inr s =>
    obtain ⟨C,i⟩ := s
    have hC : C ∈ Bs := by simpa [CompactMultiPort.liveEdges] using he
    have h := stride_lt (i.isLt.trans_le (hp C)) (List.idxOf_lt_length_iff.mpr hC)
    simp only [edgeIndex]
    omega

theorem edgeIndex_inj (hp : ∀ C, p C ≤ P) :
    Function.Injective (edgeIndex k Bs g p P) := by
  intro a d hh
  obtain ⟨a,ha⟩ := a
  obtain ⟨d,hd⟩ := d
  cases a with
  | inl t =>
    obtain ⟨e,i,j⟩ := t
    have hi : i.val < P := i.isLt.trans_le (hp _)
    have hj : j.val < P := j.isLt.trans_le (hp _)
    have hr := stride_lt hj hi
    have hs := stride_lt hr (k e).isLt
    cases d with
    | inl t =>
      obtain ⟨e',i',j'⟩ := t
      have hi' : i'.val < P := i'.isLt.trans_le (hp _)
      have hj' : j'.val < P := j'.isLt.trans_le (hp _)
      have hr' := stride_lt hj' hi'
      simp only [edgeIndex] at hh
      have hh' : (P*P)*(k e).val+(P*i.val+j.val) = (P*P)*(k e').val+(P*i'.val+j'.val) := by omega
      obtain ⟨hee,hrest⟩ := stride_inj hr hr' hh'
      have ee := k.injective (Fin.ext hee)
      subst e'
      obtain ⟨hii,hjj⟩ := stride_inj hj hj' hrest
      exact Subtype.ext (congrArg Sum.inl (congrArg (fun z => (⟨e,z⟩ : Ext G p)) (Prod.ext (Fin.ext hii) (Fin.ext hjj))))
    | inr s =>
      obtain ⟨C,i'⟩ := s
      simp only [edgeIndex] at hh
      omega
  | inr s =>
    obtain ⟨C,i⟩ := s
    have hi : i.val < P := i.isLt.trans_le (hp _)
    cases d with
    | inl t =>
      obtain ⟨e,i',j'⟩ := t
      have hi' : i'.val < P := i'.isLt.trans_le (hp _)
      have hj' : j'.val < P := j'.isLt.trans_le (hp _)
      have hr' := stride_lt hj' hi'
      have hs := stride_lt hr' (k e).isLt
      simp only [edgeIndex] at hh
      omega
    | inr s =>
      obtain ⟨D,j⟩ := s
      have hC : C ∈ Bs := by simpa [CompactMultiPort.liveEdges] using ha
      have hj : j.val < P := j.isLt.trans_le (hp _)
      simp only [edgeIndex] at hh
      have hh' : P*Bs.idxOf C+i.val = P*Bs.idxOf D+j.val := by omega
      obtain ⟨hcd,hij⟩ := stride_inj hi hj hh'
      have hCD := (List.idxOf_inj hC).mp hcd
      subst D
      exact Subtype.ext (congrArg Sum.inr (congrArg (fun z => (⟨C,z⟩ : Spoke p)) (Fin.ext hij)))

def edgeEmb (hp : ∀ C, p C ≤ P) :
    AE Bs g p ↪ Fin ((P*P)*ne+P*Bs.length) :=
  ⟨fun e => ⟨edgeIndex k Bs g p P e,edgeIndex_lt k Bs g p P hp e⟩,
    fun _ _ h => edgeIndex_inj k Bs g p P hp (congrArg Fin.val h)⟩

#print axioms edgeEmb
#print axioms portEmb
end PCTSP.RuntimeMultiPortLabels
