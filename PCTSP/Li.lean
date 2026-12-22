module

public import PCTSP.Split
public import PCTSP.Optimum

@[expose] public section

/-!
Parsimony at fixed, nonuniform heights, and equality of the rooted cut
relaxation with Li's degree formulation on a metric. The complete graph
uses the same pair labels as the uniform splitting lemma: (a,b) and (b,a)
are parallel undirected edges. A diagonal label never crosses a cut, and
its weight in the solution of the degree formulation is zero.
-/
namespace PCTSP.Li
open Finset Split Eliminate

variable {V : Type} [DecidableEq V]

def complete (V : Type) : Graph V (V × V) := ⟨Prod.fst,Prod.snd⟩
def lengths (d : V → V → ℚ) (e : V × V) := d e.1 e.2

def Cross (r : V) (S : Finset V) (v : V) : Prop :=
  (r ∉ S ∧ v ∈ S) ∨ (r ∈ S ∧ v ∉ S)

private def Match (r x y : V) (S T : Finset V) : Prop :=
  (Cross r S x ∧ Cross r T y) ∨ (Cross r S y ∧ Cross r T x)

/-- Keep the two original demands, possibly exchanging which of the
uncrossed sets carries which demand. -/
private theorem swap {r x y : V} {S T : Finset V} (h : Cross r S x) (k : Cross r T y) :
    Match r x y (S ∩ T) (S ∪ T) ∨ Match r x y (S \ T) (T \ S) := by
  rcases h with ⟨rs,xs⟩|⟨rs,xs⟩ <;> rcases k with ⟨rt,yt⟩|⟨rt,yt⟩ <;>
    by_cases xt : x ∈ T <;> by_cases ys : y ∈ S <;> simp [Match,Cross,rs,rt,xs,xt,ys,yt]

variable [Fintype V] {r s u v : V} {y : V → ℚ} {q : V × V → ℚ}
    {d : V → V → ℚ} {S T : Finset V}

theorem mass_cap (q : V × V → ℚ) (S : Finset V) :
    mass q ((complete V).cut S) = cap q S := by
  rw [mass,Graph.cut,sum_filter,cap]
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [complete,sep,ha,hb]

omit [DecidableEq V] in
theorem cost_length (d : V → V → ℚ) (q : V × V → ℚ) :
    cost (lengths d) q = length d q := by
  apply sum_congr rfl
  intro e _
  exact mul_comm _ _

private def Cuts (r : V) (y : V → ℚ) (q : V × V → ℚ) : Prop :=
  ∀ S v, Cross r S v → 2 * y v ≤ cap q S

private theorem toCuts (p : Model.Feasible (complete V) r q y) : Cuts r y q := by
  intro S v h
  rcases h with ⟨hr,hv⟩|⟨hr,hv⟩
  · rw [← mass_cap]; exact p.hcut S hr v hv
  · rw [← cap_compl q S,← mass_cap]
    exact p.hcut _ (by simpa using hr) v (mem_compl.mpr hv)

private def Tight (r : V) (y : V → ℚ) (q : V × V → ℚ) (s : V) (S : Finset V) : Prop :=
  s ∉ S ∧ ∃ x, Cross r S x ∧ cap q S = 2 * y x

private def Blocked (r : V) (y : V → ℚ) (q : V × V → ℚ) (s u v : V) : Prop :=
  ∃ S, Tight r y q s S ∧ u ∈ S ∧ v ∈ S

private theorem unite (p : Model.Feasible (complete V) r q y) (hu : neighbor q s u)
    (hs : Tight r y q s S) (ht : Tight r y q s T) (us : u ∈ S) (ut : u ∈ T) :
    Tight r y q s (S ∪ T) := by
  obtain ⟨hs,x,hx,hcs⟩ := hs
  obtain ⟨ht,z,hz,hct⟩ := ht
  have hc := toCuts p
  have lower := strict_diff p.hx hu hs ht us ut
  have upper := submod p.hx S T
  refine ⟨by simp [hs,ht],?_⟩
  rcases swap hx hz with (⟨h,k⟩|⟨h,k⟩)|(⟨h,k⟩|⟨h,k⟩)
  · exact ⟨z,k,by linarith only [hcs,hct,upper,hc _ _ h,hc _ _ k]⟩
  · exact ⟨x,k,by linarith only [hcs,hct,upper,hc _ _ h,hc _ _ k]⟩
  · exfalso; linarith only [hcs,hct,lower,hc _ _ h,hc _ _ k]
  · exfalso; linarith only [hcs,hct,lower,hc _ _ h,hc _ _ k]

/-- Largest nonroot demand, in units of height, with the empty maximum 0. -/
def peak (r : V) (y : V → ℚ) : ℚ :=
  (insert 0 ((univ.erase r).image y)).max' (insert_nonempty _ _)



private def need (r : V) (y : V → ℚ) (s : V) : ℚ := if s = r then peak r y else y s

private theorem peak_mem (r : V) (y : V → ℚ) : peak r y = 0 ∨ ∃ v, v ≠ r ∧ y v = peak r y := by
  have h : peak r y ∈ insert 0 ((univ.erase r).image y) := max'_mem _ _
  simpa using h

private theorem no_block_cover (p : Model.Feasible (complete V) r q y)
    (hs : 2 * need r y s < cap q {s}) (ht : Tight r y q s S)
    (all : ∀ u, neighbor q s u → u ∈ S) : False := by
  obtain ⟨hsS,x,hx,hcap⟩ := ht
  have hd := degree_cover p.hx hsS all
  have h0 := cap_nonneg p.hx (insert s S)
  by_cases sr : s = r
  · subst s
    have ne : x ≠ r := by
      intro h
      subst x
      simp [Cross,hsS] at hx
    have hp : y x ≤ peak r y := le_max' _ _ (mem_insert_of_mem
      (mem_image_of_mem y (by simp [ne] : x ∈ univ.erase r)))
    rw [need,ite_eq_left rfl] at hs
    linarith
  rw [need,ite_eq_right sr] at hs
  by_cases sx : s = x
  · subst x; linarith
  have hnew : Cross r (insert s S) x := by
    simpa [Cross,Ne.symm sr,Ne.symm sx] using hx
  linarith only [toCuts p _ _ hnew,hd,hcap,hs,p.hy0 s]

private theorem pair_exists (p : Model.Feasible (complete V) r q y)
    (hs : 2 * need r y s < cap q {s}) :
    ∃ u v, neighbor q s u ∧ neighbor q s v ∧ ¬ Blocked r y q s u v := by
  classical
  have hu : ∃ u, neighbor q s u := by
    by_contra hn
    have he := degree_cover p.hx (by simp : s ∉ (∅ : Finset V))
      (fun u hu => (hn ⟨u,hu⟩).elim)
    have h0 : cap q ∅ = 0 := by simp [cap,sep]
    have hn' : 0 ≤ need r y s := by
      unfold need
      split
      · exact le_max' _ _ (mem_insert_self _ _)
      · exact p.hy0 _
    linarith only [he,h0,hn',hs,cap_nonneg p.hx (insert s ∅)]
  obtain ⟨u,hu⟩ := hu
  by_cases h : Blocked r y q s u u
  · let F := univ.filter fun A => Tight r y q s A ∧ u ∈ A
    have hF : F.Nonempty := by
      obtain ⟨S,ht,huS,_⟩ := h
      exact ⟨S,mem_filter.mpr ⟨mem_univ _,ht,huS⟩⟩
    obtain ⟨S,hS,hmax⟩ := exists_max_image F card hF
    obtain ⟨ht,huS⟩ := (mem_filter.mp hS).2
    have hmiss : ∃ v, neighbor q s v ∧ v ∉ S := by
      by_contra hmiss
      apply no_block_cover p hs ht
      intro v hv
      by_contra h
      exact hmiss ⟨v,hv,h⟩
    obtain ⟨v,hv,hvS⟩ := hmiss
    refine ⟨u,v,hu,hv,?_⟩
    rintro ⟨T,htT,huT,hvT⟩
    have hmem : S ∪ T ∈ F := mem_filter.mpr
      ⟨mem_univ _, unite p hu ht htT huS huT,mem_union_left _ huS⟩
    have hsub : S ⊂ S ∪ T :=
      ⟨subset_union_left,fun hsub => hvS (hsub (mem_union_right _ hvT))⟩
    exact (not_lt_of_ge (hmax _ hmem)) (card_lt_card hsub)
  · exact ⟨u,u,hu,hu,h⟩

private theorem gap (p : Model.Feasible (complete V) r q y)
    (ha : ¬ Blocked r y q s u v)
    {w : V} (hs : r ∉ S) (hw : w ∈ S) (hc : shrinks S s u v) : 2 * y w < cap q S := by
  apply lt_of_le_of_ne (toCuts p S w (Or.inl ⟨hs,hw⟩))
  intro h
  apply ha
  rcases hc with ⟨hsS,hu,hv⟩ | ⟨hsS,hu,hv⟩
  · exact ⟨S,⟨hsS,w,Or.inl ⟨hs,hw⟩,h.symm⟩,hu,hv⟩
  · exact ⟨Sᶜ,⟨by simpa using hsS,w,Or.inr ⟨mem_compl.mpr hs,by simpa using hw⟩,
      by rw [cap_compl,h]⟩,mem_compl.mpr hu,mem_compl.mpr hv⟩

/-- A positive split, including two copies of one edge, strictly decreases
the total edge mass, counting the newly created edge even when a loop. -/
private theorem improve_mass (p : Model.Feasible (complete V) r q y)
    (hm : Metric d) (hs : 2 * need r y s < cap q {s}) :
    ∃ w, Model.Feasible (complete V) r w y ∧
      length d w ≤ length d q ∧ (∑ e, w e) < ∑ e, q e := by
  classical
  obtain ⟨u,v,⟨_,e,he,hqe⟩,⟨_,f,hf,hqf⟩,ha⟩ := pair_exists p hs
  obtain ⟨δ,hδ,hb,hw,_⟩ := take_step
    (fun sw : Finset V × V => r ∉ sw.1 ∧ sw.2 ∈ sw.1 ∧ shrinks sw.1 s u v)
    (fun sw => (cap q sw.1 - 2 * y sw.2)/2)
    (bound q e f) (bound_pos hqe hqf)
    (fun _ h => div_pos (sub_pos.mpr (gap p ha h.1 h.2.1 h.2.2)) (by norm_num))
  refine ⟨splitAt q u v e f δ,⟨split_nn p.hx hδ hb,p.hy0,p.hy1,p.hyr,?_⟩,
    split_length hm he hf hδ,?_⟩
  · intro S hS x hx
    rw [mass_cap,split_cap he hf]
    by_cases hsh : shrinks S s u v
    · rw [ite_eq_left hsh]
      have h := hw (S,x) ⟨hS,hx,hsh⟩
      change δ ≤ (cap q S - 2 * y x)/2 at h
      linarith only [h]
    · rw [ite_eq_right hsh,mul_zero,sub_zero]
      exact toCuts p S x (Or.inl ⟨hS,hx⟩)
  · have h := split_sum (d := fun _ _ => 1) (fun _ _ => rfl) he hf δ q
    simp [length] at h
    linarith only [h,hδ]


/-- The extra constraint fixing one height. -/
private theorem fix_height (v : V) (a : ℚ) :
    Poly (fun (z : Model.LP.Point V (V × V)) _ => Model.LP.visits z v = a) := by
  classical
  have up : Poly (fun (z : Model.LP.Point V (V × V)) _ => Model.LP.visits z v ≤ a) := by
    refine Poly.row ⟨fun i => if i = .inr v then -1 else 0,0,a⟩ (fun z t => ?_)
    simp [eval,ite_mul,Model.LP.visits]
  have dn : Poly (fun (z : Model.LP.Point V (V × V)) _ => a ≤ Model.LP.visits z v) := by
    refine Poly.row ⟨fun i => if i = .inr v then 1 else 0,0,-a⟩ (fun z t => ?_)
    simp [eval,ite_mul,Model.LP.visits]
  exact (up.conj dn).congr fun _ _ => le_antisymm_iff.symm

omit [DecidableEq V] in
private theorem limit (d : V → V → ℚ) (a : ℚ) :
    Poly (fun (z : Model.LP.Point V (V × V)) _ => length d (Model.LP.edges z) ≤ a) := by
  refine Poly.row ⟨Sum.elim (fun e => -lengths d e) (fun _ => 0),0,a⟩ (fun z t => ?_)
  rw [eval,Fintype.sum_sum_type,← cost_length]
  simp only [Sum.elim_inl,Sum.elim_inr,neg_mul,sum_neg_distrib,zero_mul,sum_const_zero,
    add_zero,zero_add,cost,Model.LP.edges]
  constructor <;> intro h <;> linarith

omit [DecidableEq V] in
private theorem total : Poly (fun (z : Model.LP.Point V (V × V)) t =>
    (∑ e, Model.LP.edges z e) ≤ t) := by
  apply (Model.LP.objective (fun _ : V × V => 1) (fun _ : V => 0)).congr
  intro z t
  simp [Model.lp,cost]

/-- Minimize the total edge mass, at the same heights and under the old
length bound. The secondary objective avoids a separate progress measure
for each splitting vertex. -/
private theorem least_mass (p : Model.Feasible (complete V) r q y) (d : V → V → ℚ) :
    ∃ z, Model.Feasible (complete V) r z y ∧ length d z ≤ length d q ∧
      ∀ w, Model.Feasible (complete V) r w y → length d w ≤ length d q →
        (∑ e, z e) ≤ ∑ e, w e := by
  have fixed : Poly (fun (z : Model.LP.Point V (V × V)) _ => ∀ v, Model.LP.visits z v = y v) :=
    Poly.all fun v => fix_height v (y v)
  have he := (Model.LP.feasible (complete V) r).conj
    (fixed.conj ((limit d (length d q)).conj total))
  obtain ⟨t,⟨z,hz,hfix,hc,ht⟩,hmin⟩ := he.min
    ⟨∑ e, q e,Model.LP.combine q y,p,fun _ => rfl,le_rfl,le_rfl⟩
    ⟨0,fun _ ⟨_,hf,_,_,hm⟩ => le_trans (sum_nonneg fun e _ => hf.hx e) hm⟩
  rw [funext hfix] at hz
  exact ⟨Model.LP.edges z,hz,hc,fun w hw hcost =>
    ht.trans (hmin _ ⟨Model.LP.combine w y,hw,fun _ => rfl,hcost,le_rfl⟩)⟩

/-- Degree formulation. In particular there is no explicit upper bound on
the nonroot heights. The root is fixed at unit height. -/
structure LiFeasible (r : V) (q : V × V → ℚ) (y : V → ℚ) : Prop where
  nn : ∀ e, 0 ≤ q e
  root : y r = 1
  root_cap : cap q {r} ≤ 2
  degree : ∀ v, v ≠ r → cap q {v} = 2 * y v
  cuts : ∀ S : Finset V, r ∉ S → ∀ v ∈ S, 2 * y v ≤ cap q S
  no_loops : ∀ v, q (v,v) = 0

/-- Li's degree formulation implies the cut relaxation: the upper bound
on every nonroot height follows by cutting off the root. -/
theorem LiFeasible.feasible (h : LiFeasible r q y) : Model.Feasible (complete V) r q y := by
  refine ⟨h.nn,?_,?_,h.root,?_⟩
  · intro v
    by_cases hr : v = r
    · rw [hr,h.root]; norm_num
    · linarith only [cap_nonneg h.nn {v},h.degree v hr]
  · intro v
    by_cases hr : v = r
    · rw [hr,h.root]
    · have hcut := h.cuts ({r} : Finset V)ᶜ (by simp) v (by simp [hr])
      rw [cap_compl] at hcut
      linarith only [hcut,h.root_cap]
  · intro S hs v hv
    rw [mass_cap]
    exact h.cuts S hs v hv

/-- Exact degrees at every vertex, including twice the largest nonroot
height at the root, without increasing the cost. -/
theorem parsimony (hm : Metric d) (p : Model.Feasible (complete V) r q y) :
    ∃ z, LiFeasible r z y ∧ cap z {r} = 2 * peak r y ∧ length d z ≤ length d q := by
  obtain ⟨z,hz,hcost,hmin⟩ := least_mass p d
  have upper (s : V) : cap z {s} ≤ 2 * need r y s := by
    by_contra hn
    obtain ⟨w,hw,hc,hlt⟩ := improve_mass hz hm (lt_of_not_ge hn)
    exact (not_lt_of_ge (hmin w hw (hc.trans hcost))) hlt
  have eq : cap z {r} = 2 * peak r y := by
    apply le_antisymm (by simpa [need] using upper r)
    rcases peak_mem r y with h|⟨v,hv,he⟩
    · rw [h,mul_zero]
      exact cap_nonneg hz.hx _
    · rw [← he]
      exact toCuts hz _ v (Or.inr ⟨mem_singleton_self _,by simp [hv]⟩)
  have hp : peak r y ≤ 1 := by
    rcases peak_mem r y with h|⟨v,_,he⟩
    · rw [h]; norm_num
    · rw [← he]; exact hz.hy1 _
  refine ⟨eraseLoops z,⟨?_,hz.hyr,?_,?_,?_,?_⟩,
    (erase_cap _ _).trans eq,(erase_cost _ hm).le.trans hcost⟩
  · intro e
    unfold eraseLoops
    split
    · exact le_rfl
    · exact hz.hx _
  · rw [erase_cap,eq]
    linarith only [hp]
  · intro v hv
    rw [erase_cap]
    exact le_antisymm (by simpa [need,hv] using upper v)
      (toCuts hz _ v (Or.inl ⟨by simp [Ne.symm hv],mem_singleton_self _⟩))
  · intro S hs v hv
    rw [erase_cap]
    exact toCuts hz S v (Or.inl ⟨hs,hv⟩)
  · intro v; simp [eraseLoops]

/-- Both rational LPs attain the same minimum, witnessed by one vector
that is feasible for both and has the prescribed root degree. -/
theorem common_optimum (d : V → V → ℚ) (r : V) (π : V → ℚ)
    (hm : Metric d) (hp : ∀ v, 0 ≤ π v) :
    ∃ z y, LiFeasible r z y ∧ Model.Feasible (complete V) r z y ∧
      cap z {r} = 2 * peak r y ∧
      ∀ w h, Model.Feasible (complete V) r w h ∨ LiFeasible r w h →
        Model.lp (lengths d) π y z ≤ Model.lp (lengths d) π h w := by
  obtain ⟨x,y,hf,hmin⟩ := Model.lp_min (complete V) r (c := lengths d) (fun e => hm.nonneg _ _) hp
  obtain ⟨z,hz,he,hc⟩ := parsimony hm hf
  refine ⟨z,y,hz,hz.feasible,he,?_⟩
  intro w h hw
  apply le_trans _ (hmin _ _ (hw.elim id LiFeasible.feasible))
  simp only [Model.lp,cost_length]
  exact add_le_add hc le_rfl

end PCTSP.Li
