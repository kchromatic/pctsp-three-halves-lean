module

public import PCTSP.GrowthV8Trace
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

/-! Size and exact-arithmetic certificates attached to the executable
ordered growth, for a sparse representation of the current data. -/
namespace PCTSP.ExecutableGrowthV8
open Finset Growth Growth.Next ExecutableSupplementV7
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {g : Graph V E} {Q : Finset V} {flag : Bool} {c : E → ℚ} {β : V → ℚ}
variable {b : ℕ}

/-- The actual reduced rational representation is no larger than any
nonnegative numerator/denominator representation from the grid proof. -/
theorem fits_inputBits {x : ℚ} (h : Fits b x) : InputBits b x := by
  obtain ⟨n,d,hn,hd,hb,he⟩ := h
  have he' : x = Rat.divInt (n : ℤ) (d : ℤ) := by simpa [Rat.divInt_eq_div] using he
  have hdn : x.den ∣ d := by
    rw [he']
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd n d)
  have hdle := Nat.le_of_dvd hd hdn
  have hnle : x.num.natAbs ≤ n := by
    by_cases hz : n = 0
    · simp [he,hz]
    have heq : x.num ∣ (n : ℤ) := by
      rw [he']
      exact Rat.num_dvd _ (by exact_mod_cast hd.ne')
    have ha : x.num.natAbs ∣ n := by
      obtain ⟨k,hk⟩ := heq
      exact ⟨k.natAbs,by simpa [Int.natAbs_mul] using congrArg Int.natAbs hk⟩
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hz) ha
  exact ⟨hnle.trans_lt hn,hdle.trans_lt hb⟩

/-- Uniform width of each materialized coordinate at every event. -/
def bitWidth (V E : Type) [Fintype V] [Fintype E] (b : ℕ) : ℕ :=
  4 * Fintype.card V + 1 + b + b * (Fintype.card E + Fintype.card V)

theorem trail_inputBits {i : ℕ} {s : Run g Q flag c β} (p : Trail i s)
    (hc : ∀ e, InputBits b (c e)) (hb : ∀ v, InputBits b (β v)) :
    let L := bitWidth V E b
    (∀ C, InputBits L (s.p.elapsed C) ∧ InputBits L (s.p.grow C) ∧
      ∀ v, InputBits L (s.p.pay C v)) ∧
    (∀ e, InputBits L (s.p.load g e)) ∧ ∀ v, InputBits L (s.p.spent v) := by
  obtain ⟨h1,h2,h3⟩ := p.bits hc hb
  exact ⟨fun C => ⟨fits_inputBits (h1 C).1,fits_inputBits (h1 C).2.1,
      fun v => fits_inputBits ((h1 C).2.2 v)⟩,
    fun e => fits_inputBits (h2 e),fun v => fits_inputBits (h3 v)⟩

/-- A candidate duration (whether or not selected) lies on the same
common-denominator grid, with at most one extra doubling. -/
theorem candidate_inputBits {i : ℕ} {s : Run g Q flag c β} (p : Trail i s)
    (hc : ∀ e, InputBits b (c e)) (hb : ∀ v, InputBits b (β v))
    (d : Rates s) (a : Growth.Next.Table V E) (cur : Current d a)
    {row : E ⊕ V} {t : ℚ} (hit : candidate c β a row = some t) :
    InputBits (bitWidth V E b + 2) t := by
  obtain ⟨D,hD,sc⟩ := scale_bits hc hb
  obtain ⟨rep,scaled⟩ := p.represented sc
  have grid : Grid (D*2^i*2) t ∧ 0 ≤ t ∧ t ≤ (2^b:ℕ) := by
    rcases cur.trigger row t hit with ⟨rfl,e,_,_⟩ | ⟨ht,binding⟩
    · exact ⟨⟨0,by simp⟩,le_rfl,by positivity⟩
    cases row with
    | inl e =>
      obtain ⟨he,hbind⟩ := binding
      have hg := Grid.bind (rep.load g e) (scaled.cost e) (s.p.load_nonneg g e)
        (sc.costBound e) ht.le hbind ((d.speed_edge e).resolve_left he.ne')
      exact ⟨hg.1,ht.le,hg.2⟩
    | inr v =>
      obtain ⟨hv,hbind⟩ := binding
      have hv' : d.q.spent v = 1 := (d.speed_vertex v).resolve_left hv.ne'
      have hg := Grid.bind (rep.spent v) (scaled.budget v) (s.p.spent_nonneg v)
        (sc.budgetBound v) ht.le hbind (.inl hv')
      exact ⟨hg.1,ht.le,hg.2⟩
  have hz : t ≤ (((i+1+1)*2^b : ℕ) : ℚ) := by
    have h : (2^b : ℕ) ≤ (i+1+1)*2^b := by
      have hl := Nat.mul_le_mul_right (2^b) (show 1 ≤ i+1+1 by omega)
      simpa only [one_mul] using hl
    exact grid.2.2.trans (by exact_mod_cast h)
  have code := grid.1.encode grid.2.1 hz
  rw [mul_assoc, ← pow_succ] at code
  -- The grid contains the same denominator D*2^(i+1).
  apply fits_inputBits (Encoded.fits (i := i+1) (j := b*(Fintype.card E+Fintype.card V)) code sc.pos hD ?_)
  have hi := p.count
  unfold bitWidth
  omega

/-- Exact row sets materialized by the sparse snapshot. -/
structure ProfileRows (V : Type) where
  elapsed : Finset (Finset V × ℚ)
  grow : Finset (Finset V × ℚ)
  payments : Finset ((Finset V × V) × ℚ)

def profileRows (s : Run g Q flag c β) : ProfileRows V :=
  ⟨s.f.fam.image (fun C => (C,s.p.elapsed C)),
    s.f.fam.image (fun C => (C,s.p.grow C)),
    (s.f.fam.product univ).image (fun pair => (pair,s.p.pay pair.1 pair.2))⟩

def ProfileRows.count (a : ProfileRows V) : ℕ := a.elapsed.card + a.grow.card + a.payments.card

/-- Cardinalities are exact: two coordinates per region and one payment
per region-vertex pair. -/
theorem profileRows_count (s : Run g Q flag c β) :
    (profileRows s).count = s.f.fam.card * (2+Fintype.card V) := by
  unfold profileRows ProfileRows.count
  rw [card_image_of_injective _ (fun x y h => congrArg Prod.fst h),
    card_image_of_injective _ (fun x y h => congrArg Prod.fst h),
    card_image_of_injective _ (fun x y h => congrArg Prod.fst h)]
  change s.f.fam.card + s.f.fam.card + (s.f.fam ×ˢ (univ : Finset V)).card = _
  rw [card_product,card_univ]
  ring

theorem profileRows_bound (s : Run g Q flag c β) :
    (profileRows s).count ≤ 2 * Fintype.card V * (2+Fintype.card V) := by
  rw [profileRows_count]
  exact Nat.mul_le_mul_right _ (s.f.sizes.1.trans' (Nat.le_add_right _ _))

/-- The mathematical row sets above are literally the snapshot lookup
representation (up to proof fields). -/
theorem snapshot_elapsed_rows (s : Run g Q flag c β) (C : Finset V) :
    (snapshotProfile s).val.elapsed C =
      ∑ row ∈ (profileRows s).elapsed, if row.1 = C then row.2 else 0 := rfl

theorem snapshot_grow_rows (s : Run g Q flag c β) (C : Finset V) :
    (snapshotProfile s).val.grow C =
      ∑ row ∈ (profileRows s).grow, if row.1 = C then row.2 else 0 := rfl

theorem snapshot_payment_rows (s : Run g Q flag c β) (C : Finset V) (v : V) :
    (snapshotProfile s).val.pay C v =
      ∑ row ∈ (profileRows s).payments, if row.1 = (C,v) then row.2 else 0 := rfl

theorem profileRows_bits {i : ℕ} {s : Run g Q flag c β} (p : Trail i s)
    (hc : ∀ e, InputBits b (c e)) (hb : ∀ v, InputBits b (β v)) :
    (∀ row ∈ (profileRows s).elapsed, InputBits (bitWidth V E b) row.2) ∧
    (∀ row ∈ (profileRows s).grow, InputBits (bitWidth V E b) row.2) ∧
    ∀ row ∈ (profileRows s).payments, InputBits (bitWidth V E b) row.2 := by
  have h := (trail_inputBits p hc hb).1
  constructor
  · intro row hr
    obtain ⟨C,_,rfl⟩ := mem_image.mp hr
    exact (h C).1
  constructor
  · intro row hr
    obtain ⟨C,_,rfl⟩ := mem_image.mp hr
    exact (h C).2.1
  · intro row hr
    obtain ⟨pr,_,rfl⟩ := mem_image.mp hr
    exact (h pr.1).2.2 pr.2

section Encoding

/-- Fixed width, least-significant-bit first binary digits. -/
def bitsLE : ℕ → ℕ → List Bool
  | 0, _ => []
  | n+1, x => decide (x % 2 = 1) :: bitsLE n (x / 2)

def unbitsLE : List Bool → ℕ
  | [] => 0
  | bit :: tail => (if bit then 1 else 0) + 2 * unbitsLE tail

theorem bitsLE_length (k x : ℕ) : (bitsLE k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [bitsLE,ih]

theorem unbits_bitsLE (k x : ℕ) (h : x < 2^k) : unbitsLE (bitsLE k x) = x := by
  induction k generalizing x with
  | zero => have hx : x = 0 := by simpa using h
            simp [bitsLE,unbitsLE,hx]
  | succ k ih =>
    have hdiv : x/2 < 2^k := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      simpa only [pow_succ] using h
    rw [bitsLE,unbitsLE,ih _ hdiv]
    have hm := Nat.mod_add_div x 2
    have hl := Nat.mod_lt x (by decide : 0<2)
    by_cases hz : x % 2 = 1 <;> simp [hz] <;> omega

/-- A fixed-width encoding of a nonnegative rational. -/
structure RatBits where
  num : List Bool
  den : List Bool

def encodeRat (L : ℕ) (x : ℚ) : RatBits := ⟨bitsLE L x.num.natAbs,bitsLE L x.den⟩
def decodeRat (p : RatBits) : ℚ := (unbitsLE p.num : ℚ) / (unbitsLE p.den : ℚ)
def RatBits.size (p : RatBits) : ℕ := p.num.length + p.den.length

theorem encodeRat_size (L : ℕ) (x : ℚ) : (encodeRat L x).size = 2*L := by
  simp [RatBits.size,encodeRat,bitsLE_length]; omega

theorem decode_encodeRat {L : ℕ} {x : ℚ} (hn : 0 ≤ x) (h : InputBits L x) :
    decodeRat (encodeRat L x) = x := by
  have hz : ((x.num.natAbs : ℕ) : ℤ) = x.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hn)
  unfold decodeRat encodeRat
  rw [unbits_bitsLE _ _ h.1,unbits_bitsLE _ _ h.2,← Int.cast_natCast,hz,x.num_div_den]

/-- Bitmask encoding and recovery with respect to a supplied enumeration. -/
def mask {A : Type} [DecidableEq A] (vs : List A) (C : Finset A) : List Bool :=
  vs.map (fun v => decide (v ∈ C))

def unmask {A : Type} [DecidableEq A] (vs : List A) (bits : List Bool) : Finset A :=
  ((vs.zip bits).filter (fun pair => pair.2)).map Prod.fst |>.toFinset

/-- Each bit corresponds to a vertex in the given enumeration. -/
theorem unmask_mask {A : Type} [DecidableEq A] (vs : List A) (C : Finset A) :
    unmask vs (mask vs C) = vs.toFinset ∩ C := by
  induction vs with
  | nil => simp [mask,unmask]
  | cons v tail ih =>
    by_cases h : v ∈ C
    · have h' : insert v tail.toFinset ∩ C = insert v (tail.toFinset ∩ C) := by
        ext w; by_cases hw : w = v <;> simp [hw,h]
      simp only [mask,unmask] at ih
      simp [mask,unmask,h,ih,h']
    · have h' : insert v tail.toFinset ∩ C = tail.toFinset ∩ C := by
        ext w; by_cases hw : w = v <;> simp [hw,h]
      simp only [mask,unmask] at ih
      simp [mask,unmask,h,ih,h']

structure RegionBits where
  region : List Bool
  elapsed : RatBits
  grow : RatBits
  payments : List RatBits

def RegionBits.size (p : RegionBits) : ℕ := p.region.length + p.elapsed.size + p.grow.size +
  (p.payments.map RatBits.size).sum

/-- Encode one actual sparse profile row. Payment columns occur in the
fixed vertex order; the region key is a vertex mask. -/
def encodeRegion (s : Run g Q flag c β) (vs : List V) (L : ℕ) (C : Finset V) : RegionBits :=
  ⟨mask vs C,encodeRat L (s.p.elapsed C),encodeRat L (s.p.grow C),
    vs.map (fun v => encodeRat L (s.p.pay C v))⟩

theorem encodeRegion_size (s : Run g Q flag c β) (vs : List V) (L : ℕ) (C : Finset V) :
    (encodeRegion s vs L C).size = vs.length + 4*L + vs.length*(2*L) := by
  simp only [encodeRegion,RegionBits.size,mask,List.length_map,encodeRat_size,List.map_map,Function.comp_def]
  have he : (List.map (fun _ : V => 2*L) vs).sum = vs.length*(2*L) := by
    induction vs with
    | nil => simp
    | cons v tail ih => simp [ih,Nat.add_mul,Nat.add_comm]
  rw [he]
  omega

/-- Decode the exact mathematical values in a sparse profile row from
its chosen bit width, including all payment columns. -/
theorem encodeRegion_correct {i : ℕ} {s : Run g Q flag c β} (p : Trail i s)
    (hc : ∀ e, InputBits b (c e)) (hb : ∀ v, InputBits b (β v))
    (vs : List V) (hv : ∀ v, v ∈ vs) (C : Finset V) :
    let row := encodeRegion s vs (bitWidth V E b) C
    unmask vs row.region = C ∧ decodeRat row.elapsed = s.p.elapsed C ∧
      decodeRat row.grow = s.p.grow C ∧
      row.payments.map decodeRat = vs.map (s.p.pay C) := by
  have h := (trail_inputBits p hc hb).1 C
  have hall : vs.toFinset = univ := by ext v; simp [hv]
  refine ⟨?_,decode_encodeRat ((s.p.nonneg C).trans (s.p.short C)) h.1,
    decode_encodeRat (s.p.nonneg C) h.2.1,?_⟩
  · simp [encodeRegion,unmask_mask,hall]
  · simp [encodeRegion,List.map_map,Function.comp_def,decode_encodeRat,s.p.positive,h.2.2]

/-- The actual ordered list of sparse profile rows, with exact finite
widths and no enumeration of the power set. -/
def encodeProfile (u : State g Q flag c β) (vs : List V) (hv : ∀ v, v ∈ vs) (L : ℕ) : List RegionBits :=
  (u.forest.regionList vs hv).map (encodeRegion u.run vs L)

theorem encodeProfile_count (u : State g Q flag c β) (vs : List V) (hv : ∀ v, v ∈ vs) (L : ℕ) :
    (encodeProfile u vs hv L).length = u.run.f.fam.card := by
  have he : (u.forest.regionList vs hv).toFinset = u.run.f.fam := by
    ext S
    simp [u.forest.regionList_mem vs hv,u.same]
  rw [← he,List.toFinset_card_of_nodup (u.forest.regionList_nodup vs hv)]
  simp [encodeProfile]

theorem encodeProfile_bound (u : State g Q flag c β) (vs : List V) (hv : ∀ v, v ∈ vs) (L : ℕ) :
    ((encodeProfile u vs hv L).map RegionBits.size).sum ≤
      2 * Fintype.card V * (vs.length + 4*L + vs.length*(2*L)) := by
  have he (ls : List (Finset V)) :
      (ls.map (fun C => (encodeRegion u.run vs L C).size)).sum =
        ls.length*(vs.length + 4*L + vs.length*(2*L)) := by
    induction ls with
    | nil => simp
    | cons C tail ih => simp [encodeRegion_size,ih,Nat.add_mul,Nat.add_comm]
  simp only [encodeProfile,List.map_map,Function.comp_def,he]
  have hlen : (u.forest.regionList vs hv).length = u.run.f.fam.card := by
    simpa [encodeProfile] using encodeProfile_count u vs hv L
  rw [hlen]
  exact Nat.mul_le_mul_right _ (u.run.f.sizes.1.trans' (Nat.le_add_right _ _))

end Encoding

section HistoryEncoding
variable {W : Finset V} {D : Finset E} {fam : Finset (Finset V)}

omit [Fintype V] [Fintype E] in
/-- The number of nodes in the actual retained merger tree is linear in
its ground set, not just the number of distinct region labels. -/
theorem historyNodes_bound (h : HistoryData g Q W D fam) (hne : W.Nonempty) :
    (historySets h).length + 1 ≤ 2*W.card := by
  induction h with
  | start W h =>
    have hp := card_pos.mpr hne
    change 1 + 1 ≤ 2*W.card
    omega
  | @merge A B DA DB ls rs p q dis e cross ih jh =>
    have ha : A.Nonempty := cross.elim (fun h => ⟨_,h.1⟩) (fun h => ⟨_,h.1⟩)
    have hb : B.Nonempty := cross.elim (fun h => ⟨_,h.2⟩) (fun h => ⟨_,h.2⟩)
    have hl := ih ha
    have hr := jh hb
    simp only [historySets,List.length_cons,List.length_append,card_union_of_disjoint dis]
    omega

/-- Each tree node stores a leaf/merger flag, its vertex mask, and a
one-hot edge mask (empty on a leaf). The preorder determines its shape. -/
structure HistoryBits where
  merger : Bool
  region : List Bool
  edge : List Bool

def HistoryBits.size (p : HistoryBits) : ℕ := 1+p.region.length+p.edge.length

def encodeHistory {W : Finset V} {D : Finset E} {fam : Finset (Finset V)}
    (h : HistoryData g Q W D fam) (vs : List V) (es : List E) : List HistoryBits :=
  match h with
  | .start W _ => [⟨false,mask vs W,mask es ∅⟩]
  | @HistoryData.merge _ _ _ _ _ _ A B _ _ _ _ p q _ e _ =>
      ⟨true,mask vs (A ∪ B),mask es {e}⟩ :: encodeHistory p vs es ++ encodeHistory q vs es

omit [Fintype V] [Fintype E] in
theorem encodeHistory_count (h : HistoryData g Q W D fam) (vs : List V) (es : List E) :
    (encodeHistory h vs es).length = (historySets h).length := by
  induction h with
  | start W h => rfl
  | merge p q d e cross ih jh => simp [encodeHistory,historySets,ih,jh]

omit [Fintype V] [Fintype E] in
theorem encodeHistory_size (h : HistoryData g Q W D fam) (vs : List V) (es : List E) :
    ((encodeHistory h vs es).map HistoryBits.size).sum =
      (historySets h).length * (1+vs.length+es.length) := by
  induction h with
  | start W h => simp [encodeHistory,historySets,HistoryBits.size,mask]
  | merge p q d e cross ih jh =>
    simp [encodeHistory,historySets,HistoryBits.size,mask,ih,jh,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Encode the preorder of each recorded final component. -/
def encodeParts (rf : RecordedForest g Q) (vs : List V) (es : List E) :
    (ps : List (Finset V)) → (∀ A ∈ ps, A ∈ rf.f.P) → List (List HistoryBits)
  | [], _ => []
  | A :: tail, hp => encodeHistory (rf.data A (hp _ List.mem_cons_self)) vs es ::
      encodeParts rf vs es tail (fun S hs => hp S (List.mem_cons_of_mem _ hs))

def encodeForest (rf : RecordedForest g Q) (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) :
    List (List HistoryBits) := encodeParts rf vs es (rf.parts vs) (fun A h => (rf.parts_mem vs hv A).mp h)

def historyPayloadSize (rows : List (List HistoryBits)) : ℕ :=
  (rows.map (fun ts => (ts.map HistoryBits.size).sum)).sum

omit [Fintype E] in
private theorem encodeParts_bound (rf : RecordedForest g Q) (vs : List V) (es : List E)
    (ps : List (Finset V)) (hp : ∀ A ∈ ps, A ∈ rf.f.P) :
    historyPayloadSize (encodeParts rf vs es ps hp) ≤
      ps.length * (2*Fintype.card V*(1+vs.length+es.length)) := by
  induction ps with
  | nil => simp [encodeParts,historyPayloadSize]
  | cons A tail ih =>
    have hA := hp A List.mem_cons_self
    have hl := historyNodes_bound (rf.data A hA) (rf.f.nonempty A hA)
    have hcard : A.card ≤ Fintype.card V := card_le_univ A
    have hs : (historySets (rf.data A hA)).length ≤ 2*Fintype.card V := by omega
    have hsz := Nat.mul_le_mul_right (1+vs.length+es.length) hs
    have ht := ih (fun S hs => hp S (List.mem_cons_of_mem _ hs))
    simp only [encodeParts,historyPayloadSize,List.map_cons,List.sum_cons,encodeHistory_size,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

omit [Fintype E] in
theorem encodeForest_bound (rf : RecordedForest g Q) (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) :
    historyPayloadSize (encodeForest rf vs es hv) ≤
      Fintype.card V * (2*Fintype.card V*(1+vs.length+es.length)) := by
  have hparts : (rf.parts vs).toFinset = rf.f.P := by ext A; simp [rf.parts_mem vs hv]
  have he : (rf.parts vs).length = rf.f.P.card := by rw [← hparts,List.toFinset_card_of_nodup (rf.parts_nodup vs)]
  exact (encodeParts_bound rf vs es _ _).trans
    (Nat.mul_le_mul_right _ (he.le.trans rf.f.count))

/-- Size of an actual sparse snapshot plus the retained merger history.
The input graph, rational cost and budget arrays are separately supplied.
Vertex and edge orderings specify fixed mask and column lengths. -/
def statePayloadSize (u : State g Q flag c β) (vs : List V) (es : List E)
    (hv : ∀ v, v ∈ vs) (b : ℕ) : ℕ :=
  historyPayloadSize (encodeForest u.forest vs es hv) +
    ((encodeProfile u vs hv (bitWidth V E b)).map RegionBits.size).sum

theorem statePayload_bound (u : State g Q flag c β) (vs : List V) (es : List E)
    (nv : vs.Nodup) (ne : es.Nodup) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) (b : ℕ) :
    let n := Fintype.card V
    let m := Fintype.card E
    let L := bitWidth V E b
    statePayloadSize u vs es hv b ≤ n * (2*n*(1+n+m)) + 2*n*(n+4*L+n*(2*L)) := by
  have hv' : vs.toFinset = univ := by ext v; simp [hv]
  have he' : es.toFinset = univ := by ext e; simp [he]
  have hn : vs.length = Fintype.card V := by rw [← List.toFinset_card_of_nodup nv,hv',card_univ]
  have hm : es.length = Fintype.card E := by rw [← List.toFinset_card_of_nodup ne,he',card_univ]
  have h1 := encodeForest_bound u.forest vs es hv
  have h2 := encodeProfile_bound u vs hv (bitWidth V E b)
  rw [hn,hm] at h1
  rw [hn] at h2
  exact Nat.add_le_add h1 h2

end HistoryEncoding

/-- The actual deterministic completed output satisfies the grid width
bound, not merely some existential growth execution. -/
theorem Output.finalBits {edges : List E} {vertices : List V} {u : State g Q flag c β} {j : ℕ}
    (o : Output edges vertices u j) (hc : ∀ e, InputBits b (c e)) (hb : ∀ v, InputBits b (β v)) :
    ∀ C, InputBits (bitWidth V E b) (o.finished.elapsed C) ∧
      InputBits (bitWidth V E b) (o.finished.grow C) ∧
      ∀ v, InputBits (bitWidth V E b) (o.finished.pay C v) := by
  obtain ⟨z,tr,h1,h2,h3,_⟩ := o.execution.final_trail
  rw [h1,h2,h3]
  exact (trail_inputBits tr hc hb).1

end PCTSP.ExecutableGrowthV8
