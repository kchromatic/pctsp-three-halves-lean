module

public import Uniform.Frontier.Compress

@[expose] public section


/-!
WTAP interface for explicit tables. A column is a purchase mask and a
row of the incidence table lists the links covering an edge. Append one
miss indicator per edge, reduce support, and remove these temporary bits.
-/
namespace WTAP.Frontier.Masks
open Compress Turing.MultiTapeTM ComputableInPolyTime

def miss (row k : Key) := !(row.zip k).any (fun b => b.1 && b.2)
def tag (rows : List Key) (k : Key) := k ++ rows.map (fun r => miss r k)
def add (rows : List Key) (t : Table) : Table := (t.1.map (tag rows),t.2)
def strip (l : ℕ) (t : Table) : Table := (t.1.map (List.take l),t.2)

def reduce (l : ℕ) (rows : List Key) (t : Table) :=
  strip l (compress (l+rows.length) (add rows t))

def Sized (l : ℕ) (ks : List Key) := ∀ k ∈ ks, k.length = l

theorem valid_add {t : Table} (ht : Valid t) (rows : List Key) : Valid (add rows t) :=
  ⟨by simp [add,ht.dim],ht.mass,ht.pos⟩

abbrev Raw := ℕ × List Key × Table
abbrev Input := {x : Raw // Valid x.2.2 ∧ Sized x.1 x.2.1 ∧ Sized x.1 x.2.2.1}
abbrev rawEnc := encProd encUnary (encProd keysEnc tableEnc)
def enc : Input ↪ List Bool := ⟨fun x => rawEnc x.val,fun _ _ h =>
  Subtype.ext (rawEnc.injective h)⟩

theorem miss_time : ComputableInPolyTime (fun x : Key × Key => miss x.1 x.2)
    (encProd keyEnc keyEnc) encBool := by
  exact bool_not.comp (anyWithInput (test := fun _ b => b.1 && b.2)
    (zip encBool encBool) (bool_and.comp (snd _ _)))

theorem tag_time : ComputableInPolyTime (fun x : List Key × Key => tag x.1 x.2)
    (encProd keysEnc keyEnc) keyEnc := by
  have hm := mapWithInput (f := fun z : List Key × Key => fun r => miss r z.2)
    (fst keysEnc keyEnc) (miss_time.comp ((snd _ _).prod (fst _ _).snd'))
  exact (listAppend encBool).comp ((snd keysEnc keyEnc).prod hm)

def prepare (x : Input) : Compress.Input :=
  ⟨(x.val.1+x.val.2.1.length, add x.val.2.1 x.val.2.2),valid_add x.property.1 _⟩

theorem prepare_time : ComputableInPolyTime prepare enc Compress.enc := by
  have hx : ComputableInPolyTime (fun x : Input => x.val) enc rawEnc := .of_eq fun _ => rfl
  have hr := hx.snd'.fst'
  have ht := hx.snd'.snd'
  have dim := unary_add.comp (hx.fst'.prod ((length_list keyEnc).comp hr))
  have keys := mapWith (f := fun z : List Key × Key => tag z.1 z.2) tag_time hr ht.fst'
  exact (dim.prod (keys.prod ht.snd')).of_enc_eq fun _ => rfl

theorem reduce_time : ComputableInPolyTime
    (fun p : Input => reduce p.val.1 p.val.2.1 p.val.2.2) enc tableEnc := by
  have hx : ComputableInPolyTime (fun x : Input => x.val) enc rawEnc := .of_eq fun _ => rfl
  have h := compress_time.comp prepare_time
  have ht : ComputableInPolyTime (fun z : ℕ × Key => z.2.take z.1)
      (encProd encUnary keyEnc) keyEnc :=
    (takeUnary encBool).comp ((snd _ _).prod (fst _ _))
  exact (mapWith (f := fun z : ℕ × Key => z.2.take z.1) ht hx.fst' h.fst').prod h.snd'

theorem strip_add {l : ℕ} (rows : List Key) (t : Table) (ht : Sized l t.1) :
    strip l (add rows t) = t := by
  have eq : (t.1.map (tag rows)).map (List.take l) = t.1 := by
    rw [List.map_map]
    refine (List.map_congr_left (g := fun a => a) ?_).trans (List.map_id' _)
    intro k hk
    exact List.take_left' (ht k hk)
  exact Prod.ext eq rfl

theorem tagged_sublist {l : ℕ} {rows : List Key} {t v : Table}
    (ht : Sized l t.1) (h : List.Sublist v.1 (add rows t).1) :
    List.Sublist (strip l v).1 t.1 ∧ add rows (strip l v) = v := by
  obtain ⟨ks,hs,eq⟩ := List.sublist_map_iff.mp h
  have hv : add rows (ks,v.2) = v := Prod.ext eq.symm rfl
  have he : strip l v = (ks,v.2) := by
    have e := strip_add (l := l) rows (ks,v.2) (fun k hk => ht k (hs.subset hk))
    rwa [hv] at e
  rw [he]
  exact ⟨hs,hv⟩

#print axioms reduce_time

def chance (f : Key → Bool) (t : Table) : ℚ :=
  ((List.range t.2.length).map fun j =>
    if f (t.1.getD j []) then t.2.getD j 0 else 0).sum

theorem tagged_marginal (i : ℕ) (rows : List Key) (f : Key → Bool)
    (t : Table) (ht : Valid t) (agree : ∀ k ∈ t.1, (tag rows k).getD i false = f k) :
    marginal i (add rows t) = chance f t := by
  unfold marginal chance
  congr 1
  apply List.map_congr_left
  intro j hj
  have h : j < t.1.length := (List.mem_range.mp hj).trans_eq ht.dim
  have h' : j < (t.1.map (tag rows)).length := by simpa using h
  simp only [add,bit,List.getD_eq_getElem _ _ h',List.getElem_map,
    agree _ (List.getElem_mem _),List.getD_eq_getElem _ _ h]
  split <;> simp

theorem purchase (l i : ℕ) (hi : i < l) (rows : List Key)
    (t : Table) (ht : Valid t) (hs : Sized l t.1) :
    marginal i (add rows t) = chance (fun k => k.getD i false) t := by
  apply tagged_marginal _ _ _ _ ht
  intro k hk
  have h : i < k.length := hi.trans_eq (hs k hk).symm
  simp only [tag,List.getD_eq_getElem?_getD,List.getElem?_append_left h]

theorem missed (l : ℕ) (rows : List Key) (i : ℕ) (hi : i < rows.length)
    (t : Table) (ht : Valid t) (hs : Sized l t.1) :
    marginal (l+i) (add rows t) = chance (miss rows[i]) t := by
  apply tagged_marginal _ _ _ _ ht
  intro k hk
  have le : k.length ≤ l+i := by rw [hs k hk]; omega
  rw [tag,List.getD_eq_getElem?_getD,List.getElem?_append_right le,hs k hk,
    Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_eq_getElem hi]
  rfl

/-- Positive normalized weights, original masks in the same relative order,
at most 1 + l + e entries, and all purchase and miss probabilities unchanged.
The incidence assumption on the rows is implicit in the meaning of 'miss'.
The stronger conclusion below also handles unequal row widths via zip. -/
theorem reduce_spec (l : ℕ) (rows : List Key) (t : Table) (ht : Valid t) (hs : Sized l t.1) :
    let v := reduce l rows t
    Valid v ∧ List.Sublist v.1 t.1 ∧ v.1.length ≤ 1 + l + rows.length ∧
      (∀ i < l, chance (fun k => k.getD i false) v = chance (fun k => k.getD i false) t) ∧
      ∀ row ∈ rows, chance (miss row) v = chance (miss row) t := by
  let a := compress (l+rows.length) (add rows t)
  let v := strip l a
  obtain ⟨hv,hlen,sub,stats⟩ := compress_spec (l+rows.length) (add rows t) (valid_add ht _)
  have va : Valid a := hv
  obtain ⟨sub',eq⟩ := tagged_sublist (v := a) hs sub
  have vv : Valid v := ⟨by simp [v,strip,va.dim],va.mass,va.pos⟩
  have sv : Sized l v.1 := fun k hk => hs k (sub'.subset hk)
  refine ⟨vv,sub',?_,?_,?_⟩
  · have hb : a.1.length ≤ l+rows.length+1 := hlen
    change (a.1.map (List.take l)).length ≤ _
    rw [List.length_map]
    omega
  · intro i hi
    change chance _ v = _
    rw [← purchase l i hi rows v vv sv,← purchase l i hi rows t ht hs]
    exact (congrArg (marginal i) eq).trans (stats i (by omega))
  · intro row mem
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    change chance _ v = _
    rw [← missed l rows i hi v vv sv,← missed l rows i hi t ht hs]
    exact (congrArg (marginal (l+i)) eq).trans (stats (l+i) (by omega))

#print axioms reduce_spec

/-- An edge is covered exactly when some selected link is incident to it. -/
theorem hit_iff (row k : Key) :
    miss row k = false ↔ ∃ j : ℕ, row[j]? = some true ∧ k[j]? = some true := by
  simp only [miss,Bool.not_eq_false',List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨a,b⟩,h,rfl,rfl⟩
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp h
    exact ⟨j,List.getElem?_zip_eq_some.mp hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨(true,true),List.mem_iff_getElem?.mpr ⟨j,List.getElem?_zip_eq_some.mpr hj⟩,rfl,rfl⟩

def Covers (rows : List Key) (k : Key) :=
  ∀ row ∈ rows, ∃ j : ℕ, row[j]? = some true ∧ k[j]? = some true

/-- Cost-independent rounding properties survive compression, for any
coordinate upper bounds. The row width equals the number of links. -/
theorem rounding (p : Input) (b : ℕ → ℚ)
    (cover : ∀ k ∈ p.val.2.2.1, Covers p.val.2.1 k)
    (bound : ∀ i < p.val.1, chance (fun k => k.getD i false) p.val.2.2 ≤ b i) :
    let v := reduce p.val.1 p.val.2.1 p.val.2.2
    Valid v ∧ Sized p.val.1 v.1 ∧ v.1.length ≤ 1 + p.val.1 + p.val.2.1.length ∧
      (∀ k ∈ v.1, Covers p.val.2.1 k) ∧
      ∀ i < p.val.1, chance (fun k => k.getD i false) v ≤ b i := by
  obtain ⟨hv,sub,hlen,he,_⟩ := reduce_spec p.val.1 p.val.2.1 p.val.2.2
    p.property.1 p.property.2.2
  exact ⟨hv,fun k hk => p.property.2.2 k (sub.subset hk),hlen,
    fun k hk => cover k (sub.subset hk),fun i hi => (he i hi).trans_le (bound i hi)⟩

#print axioms rounding
end WTAP.Frontier.Masks
