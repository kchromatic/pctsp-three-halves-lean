module

public import PCTSP.TwinRound

@[expose] public section

/-!
The contraction proof uses finite-set vertex labels, and its twin gadget
uses dummy pair-edge labels at every ambient vertex. A concrete auxiliary
graph needs only the live labels. The following construction gives an
explicit polynomial-size graph and restricts the fractional vector to it.
-/
namespace PCTSP.Compact
open Finset Model
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {W T : Finset V} {F : Finset E}

def restrict (g : Graph V E) (W : Finset V) (F : Finset E)
    (ends : ∀ e ∈ F, g.a e ∈ W ∧ g.b e ∈ W) :
    Graph (↥W) (↥F) :=
  ⟨fun e => ⟨g.a e, (ends e e.property).1⟩,
    fun e => ⟨g.b e, (ends e e.property).2⟩⟩

def terminals (W T : Finset V) : Finset (↥W) := univ.filter (fun v => v.val ∈ T)

private lemma image_subtype {α : Type} [DecidableEq α] {A : Finset α}
    (S : Finset (↥A)) (v : ↥A) :
    v.val ∈ S.image Subtype.val ↔ v ∈ S := by
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := mem_image.mp h
    rwa [Subtype.ext he] at hu
  · intro h
    exact mem_image.mpr ⟨v,h,rfl⟩

private lemma cut_mem {X Y : Type} [DecidableEq X] [Fintype Y] (h : Graph X Y)
    (S : Finset X) (e : Y) : e ∈ h.cut S ↔
    (h.a e ∈ S ∧ h.b e ∉ S) ∨ (h.b e ∈ S ∧ h.a e ∉ S) := by
  exact Finset.mem_filter_univ _

theorem cut_image (ends : ∀ e ∈ F, g.a e ∈ W ∧ g.b e ∈ W) (S : Finset (↥W)) :
    ((restrict g W F ends).cut S).image Subtype.val = F ∩ g.cut (S.image Subtype.val) := by
  ext e
  constructor
  · intro he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    refine mem_inter.mpr ⟨i.property,?_⟩
    rw [cut_mem] at hi ⊢
    simp only [restrict] at hi ⊢
    rw [image_subtype S (⟨g.a i, (ends i i.property).1⟩ : ↥W),
      image_subtype S (⟨g.b i, (ends i i.property).2⟩ : ↥W)]
    exact hi
  · intro he
    obtain ⟨hF,hcut⟩ := mem_inter.mp he
    refine mem_image.mpr ⟨⟨e,hF⟩,?_,rfl⟩
    rw [cut_mem] at hcut ⊢
    simp only [restrict] at hcut ⊢
    rw [image_subtype S (⟨g.a e, (ends e hF).1⟩ : ↥W),
      image_subtype S (⟨g.b e, (ends e hF).2⟩ : ↥W)] at hcut
    exact hcut

theorem term_card (S : Finset (↥W)) :
    (terminals W T ∩ S).card = (T ∩ S.image Subtype.val).card := by
  have he : (terminals W T ∩ S).image Subtype.val = T ∩ S.image Subtype.val := by
    ext v
    constructor
    · intro hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      exact mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hu).1).2,
        mem_image.mpr ⟨u,(mem_inter.mp hu).2,rfl⟩⟩
    · intro hv
      obtain ⟨ht,hs⟩ := mem_inter.mp hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
      exact mem_image.mpr ⟨u,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,hu⟩,rfl⟩
  rw [← he,card_image_of_injective _ Subtype.val_injective]

theorem cut_mass (ends : ∀ e ∈ F, g.a e ∈ W ∧ g.b e ∈ W)
    (x : E → ℚ) (support : ∀ e ∉ F, x e = 0) (S : Finset (↥W)) :
    mass (fun e => x e.val) ((restrict g W F ends).cut S) =
      mass x (g.cut (S.image Subtype.val)) := by
  symm
  unfold mass
  calc
    _ = ∑ e ∈ F ∩ g.cut (S.image Subtype.val), x e := by
      symm
      refine sum_subset inter_subset_right ?_
      intro e he hn
      exact support e (fun h => hn (mem_inter.mpr ⟨h,he⟩))
    _ = _ := by
      rw [← cut_image ends S, sum_image (fun _ _ _ _ h => Subtype.val_injective h)]

theorem fractional_restrict (ends : ∀ e ∈ F, g.a e ∈ W ∧ g.b e ∈ W)
    {x : E → ℚ} (support : ∀ e ∉ F, x e = 0) (hx : EJ.Feas g T x) :
    EJ.Feas (restrict g W F ends) (terminals W T) (fun e => x e.val) := by
  refine ⟨fun e => hx.1 e,?_⟩
  intro S hs
  rw [cut_mass ends x support S]
  apply hx.2
  rwa [oddCut,term_card] at hs

omit [DecidableEq V] in
theorem cost_restrict (c x : E → ℚ) (support : ∀ e ∉ F, x e = 0) :
    cost (fun e : ↥F => c e.val) (fun e => x e.val) = cost c x := by
  have he : (univ : Finset (↥F)).image Subtype.val = F := by
    ext e
    simp only [mem_image,mem_univ,true_and]
    exact ⟨fun ⟨v,hv⟩ => hv ▸ v.property,fun hh => ⟨⟨e,hh⟩,rfl⟩⟩
  unfold cost
  calc
    _ = ∑ e ∈ (univ : Finset (↥F)).image Subtype.val, c e * x e := by
      rw [sum_image (fun _ _ _ _ h => Subtype.val_injective h)]
    _ = ∑ e ∈ F, c e * x e := by rw [he]
    _ = _ := sum_subset (subset_univ _) fun e _ hn => by rw [support e hn,mul_zero]

/-- An integral solution on the compact graph extends by zero to the full
graph, provided all original terminals belong to the live vertex set. -/
theorem join_extend (ends : ∀ e ∈ F, g.a e ∈ W ∧ g.b e ∈ W)
    (ht : T ⊆ W) {I : Finset (↥F)}
    (hj : Join (restrict g W F ends) (terminals W T) I) :
    Join g T (I.image Subtype.val) := by
  intro S
  let pre : Finset (↥W) := univ.filter (fun v => v.val ∈ S)
  have hc : ((restrict g W F ends).cut pre).image Subtype.val = F ∩ g.cut S := by
    ext e
    constructor
    · intro he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact mem_inter.mpr ⟨i.property,by simpa [Graph.cut,restrict,pre] using hi⟩
    · intro he
      obtain ⟨hf,hs⟩ := mem_inter.mp he
      exact mem_image.mpr ⟨⟨e,hf⟩,by simpa [Graph.cut,restrict,pre] using hs,rfl⟩
  have hi : I.image Subtype.val ⊆ F := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact i.property
  have he : (I ∩ (restrict g W F ends).cut pre).image Subtype.val =
      I.image Subtype.val ∩ g.cut S := by
    rw [image_inter _ _ Subtype.val_injective,hc,← inter_assoc,inter_eq_left.mpr hi]
  have hpre : pre.image Subtype.val = W ∩ S := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hv
      exact mem_inter.mpr ⟨i.property,(mem_filter.mp hi').2⟩
    · intro hv
      obtain ⟨hw,hs⟩ := mem_inter.mp hv
      exact mem_image.mpr ⟨⟨v,hw⟩,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩
  have hleft : (I ∩ (restrict g W F ends).cut pre).card =
      (I.image Subtype.val ∩ g.cut S).card := by
    rw [← he,card_image_of_injective _ Subtype.val_injective]
  have hright : (terminals W T ∩ pre).card = (T ∩ S).card := by
    rw [term_card,hpre,← inter_assoc,inter_eq_left.mpr ht]
  simpa only [hleft,hright] using hj pre

omit [DecidableEq V] in
theorem join_cost_extend (c : E → ℚ) (I : Finset (↥F)) :
    cost c (ind (I.image Subtype.val)) = cost (fun e : ↥F => c e.val) (ind I) := by
  rw [cost_ind,cost_ind,sum_image (fun _ _ _ _ h => Subtype.val_injective h)]

end PCTSP.Compact

namespace PCTSP.CompactTwins
open Finset Model
open Contraction (block)
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    {g : Graph V E} {B T : Finset (Finset V)} {Y : Finset V}

/-- One base port for each block label that an original vertex maps to;
both ports of every split block are explicitly included. -/
def livePorts (B : Finset (Finset V)) : Finset (Finset V × Bool) :=
  (univ.image (fun v => (block B v,false))) ∪ (B ×ˢ univ)

def liveEdges (B : Finset (Finset V)) : Finset (Twins.Edge (Finset V) E) :=
  (univ : Finset (E × Bool × Bool)).image Sum.inl ∪ B.image Sum.inr

omit [DecidableEq E] [Fintype E] in
theorem ports_count (B : Finset (Finset V)) :
    (livePorts B).card ≤ Fintype.card V + 2*B.card := by
  unfold livePorts
  refine (card_union_le _ _).trans ?_
  rw [card_product,card_univ]
  have hi := card_image_le (s := (univ : Finset V)) (f := fun v => (block B v,false))
  simp only [card_univ,Fintype.card_bool] at hi ⊢
  omega

omit [Fintype V] in
theorem edges_count (B : Finset (Finset V)) :
    (liveEdges B : Finset (Twins.Edge (Finset V) E)).card = 4*Fintype.card E + B.card := by
  unfold liveEdges
  have hdis : Disjoint ((univ : Finset (E × Bool × Bool)).image (Sum.inl : _ → Twins.Edge (Finset V) E))
      (B.image Sum.inr) := by
    apply disjoint_left.mpr
    intro e ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,hj⟩ := mem_image.mp hb
    cases hj
  rw [card_union_of_disjoint hdis,card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective,card_univ]
  simp [Fintype.card_prod]
  omega

omit [DecidableEq E] [Fintype E] in
theorem port_mem (B : Finset (Finset V)) (v : V) (j : Bool) :
    Twins.port B (block B v) j ∈ livePorts B := by
  unfold Twins.port livePorts
  by_cases h : block B v ∈ B
  · exact mem_union_right _ (mem_product.mpr ⟨h,mem_univ _⟩)
  · apply mem_union_left
    simpa only [ite_eq_right h] using mem_image.mpr ⟨v,mem_univ _,rfl⟩

theorem live_ends (g : Graph V E) (B : Finset (Finset V)) :
    ∀ e ∈ liveEdges B, (Twins.graph (TwinStep.contract g B) B).a e ∈ livePorts B ∧
      (Twins.graph (TwinStep.contract g B) B).b e ∈ livePorts B := by
  intro e he
  cases e with
  | inl t =>
    obtain ⟨e,j,k⟩ := t
    exact ⟨port_mem B (g.a e) j,port_mem B (g.b e) k⟩
  | inr C =>
    have hC : C ∈ B := by simpa [liveEdges] using he
    exact ⟨mem_union_right _ (mem_product.mpr ⟨hC,mem_univ _⟩),
      mem_union_right _ (mem_product.mpr ⟨hC,mem_univ _⟩)⟩

def graph (g : Graph V E) (B : Finset (Finset V)) :
    Graph (↥(livePorts B)) (↥(liveEdges (E := E) B)) :=
  Compact.restrict (Twins.graph (TwinStep.contract g B) B) _ _ (live_ends g B)

omit [Fintype V] in
theorem split_supported (g : Graph V E) (B : Finset (Finset V)) (z : E → ℚ) :
    ∀ e ∉ liveEdges B, Twins.split (TwinStep.contract g B) B z e = 0 := by
  intro e he
  cases e with
  | inl t => exact (he (mem_union_left _ (mem_image.mpr ⟨t,mem_univ _,rfl⟩))).elim
  | inr C =>
    have hc : C ∉ B := fun h => he (mem_union_right _ (mem_image.mpr ⟨C,h,rfl⟩))
    simp [Twins.split,hc]

theorem compact_size (B : Finset (Finset V)) :
    Fintype.card (↥(livePorts B)) ≤ Fintype.card V + 2*B.card ∧
    Fintype.card (↥(liveEdges (E := E) B)) = 4*Fintype.card E+B.card := by
  simp only [Fintype.card_coe]
  exact ⟨ports_count B,edges_count B⟩

/-- A feasible split vector on the ambient graph restricts to the compact
graph without loss of feasibility, and with exactly its original cost. -/
theorem restrict_split (g : Graph V E) (B : Finset (Finset V)) (T : Finset (Finset V))
    (z : E → ℚ) (c : Twins.Edge (Finset V) E → ℚ)
    (hz : EJ.Feas (Twins.graph (TwinStep.contract g B) B) (Twins.terms T B)
      (Twins.split (TwinStep.contract g B) B z)) :
    EJ.Feas (graph g B) (Compact.terminals (livePorts B) (Twins.terms T B))
      (fun e => Twins.split (TwinStep.contract g B) B z e.val) ∧
    cost (fun e : ↥(liveEdges (E := E) B) => c e.val)
      (fun e => Twins.split (TwinStep.contract g B) B z e.val) =
      cost c (Twins.split (TwinStep.contract g B) B z) := by
  exact ⟨Compact.fractional_restrict (live_ends g B) (split_supported g B z) hz,
    Compact.cost_restrict c _ (split_supported g B z)⟩

omit [DecidableEq E] [Fintype E] in
theorem terminals_live (B : Finset (Finset V)) (Y : Finset V)
    (ht : ∀ C ∈ B, Disjoint Y C) :
    Twins.terms (TwinStep.tags Y) B ⊆ livePorts B := by
  intro i hi
  rcases mem_union.mp hi with h|h
  · obtain ⟨C,hC,rfl⟩ := mem_image.mp h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hC
    have hh : Contraction.Uncovered B v := fun A ha => disjoint_left.mp (ht A ha) hv
    exact mem_union_left _ (mem_image.mpr ⟨v,mem_univ _,by rw [TwinStep.fixed hh]⟩)
  · exact mem_union_right _ h

/-- The actual split vector of any feasible capped fractional join on the
original graph is feasible in the compact graph. -/
theorem capped_fractional (g : Graph V E) (B : Finset (Finset V)) (Y : Finset V)
    (z : E → ℚ) (hb : Contraction.Blocks B)
    (ht : ∀ C ∈ B, Disjoint Y C)
    (hz : EJ.Feas g Y z) (hcap : ∀ C ∈ B, mass z (g.cut C) ≤ 2) :
    EJ.Feas (graph g B) (Compact.terminals (livePorts B) (Twins.terms (TwinStep.tags Y) B))
      (fun e => Twins.split (TwinStep.contract g B) B z e.val) := by
  have cap : ∀ C ∈ B, mass z ((TwinStep.contract g B).cut {C}) ≤ 2 := by
    intro C hc
    rw [TwinStep.pull_cut,TwinStep.pull_block hb hc]
    exact hcap C hc
  have hsplit := Twins.feasible (TwinStep.pull_feas ht hz) cap (TwinStep.tags_disjoint ht)
  exact (restrict_split g B (TwinStep.tags Y) z (fun _ => 0) hsplit).1

/-- Thus an integral join supplied on the compact graph can be passed
back to the ambient graph used by the existing proof of capped rounding,
with its cost unchanged. -/
theorem lift_compact_join (g : Graph V E) (B : Finset (Finset V)) (Y : Finset V)
    (c : Twins.Edge (Finset V) E → ℚ) (ht : ∀ C ∈ B, Disjoint Y C)
    {I : Finset (↥(liveEdges (E := E) B))}
    (hj : Join (graph g B) (Compact.terminals (livePorts B) (Twins.terms (TwinStep.tags Y) B)) I) :
    Join (Twins.graph (TwinStep.contract g B) B) (Twins.terms (TwinStep.tags Y) B)
      (I.image Subtype.val) ∧
    cost c (ind (I.image Subtype.val)) = cost (fun e : ↥(liveEdges (E := E) B) => c e.val) (ind I) :=
  ⟨Compact.join_extend (live_ends g B) (terminals_live B Y ht) hj,
    Compact.join_cost_extend c I⟩

end PCTSP.CompactTwins
