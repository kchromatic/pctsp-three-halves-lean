module

public import PCTSP.OrderedV6
public import PCTSP.RuntimeMetricOutputV10
public import PCTSP.RuntimePipelineCorrectV9
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

@[expose] public section

/-! Native ordered-route normalization: distinguish the selected endpoint
occurrence of each prescribed vertex, delete other occurrences of those
vertices, and keep one occurrence of every remaining vertex. -/
namespace PCTSP.RuntimeOrdered
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
open Finset Model Ordered
set_option maxHeartbeats 1500000

abbrev tokenEnc := encProd encUnary encBool
abbrev tokensEnc := encList tokenEnc
abbrev citiesEnc := encList encUnary
abbrev blocksEnc := encList citiesEnc

def marked {A : Type} (xs : List (A × Bool)) : List A := (xs.filter Prod.snd).map Prod.fst

def trim {A : Type} [DecidableEq A] (xs : List (A × Bool)) : List A :=
  (xs.filter fun p => p.2 || !(marked xs).contains p.1).map Prod.fst

def normalize {A : Type} [DecidableEq A] (xs : List (A × Bool)) : List A := (trim xs).dedup

theorem marked_time : ComputableInPolyTime (@marked ℕ) tokensEnc citiesEnc := by
  exact (map (fst encUnary encBool)).comp (filterWithInput id' (snd _ _).snd')

theorem trim_time : ComputableInPolyTime (@trim ℕ _) tokensEnc citiesEnc := by
  let x := fst tokensEnc tokenEnc
  let p := snd tokensEnc tokenEnc
  let q := fst (encProd tokensEnc tokenEnc) encUnary
  let a := snd (encProd tokensEnc tokenEnc) encUnary
  have t := anyWithInput (test := fun (z : List (ℕ × Bool) × (ℕ × Bool)) a => decide (a = z.2.1)) (marked_time.comp x) (a.decide_eq' q.snd'.fst')
  have t' : ComputableInPolyTime (fun z : List (ℕ × Bool) × (ℕ × Bool) => z.2.2 || !(marked z.1).contains z.2.1) (encProd tokensEnc tokenEnc) encBool := by
    apply (bool_or.comp (p.snd'.prod (bool_not.comp t))).of_enc_eq
    intro z
    simp only [Function.comp_apply]
    congr 2
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true']
    have he : (marked z.1).contains z.2.1 = ((marked z.1).any fun a => decide (a = z.2.1)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem,List.any_eq_true,decide_eq_true_eq]
      exact ⟨fun h => ⟨z.2.1,h,rfl⟩,fun ⟨a,ha,he⟩ => he ▸ ha⟩
    rw [he]
  exact (map (fst encUnary encBool)).comp (filterWithInput id' t')

theorem normalize_time : ComputableInPolyTime (@normalize ℕ _) tokensEnc citiesEnc := dedup trim_time

private theorem trim_sublist {A : Type} [DecidableEq A] (xs : List (A × Bool)) :
    (trim xs).Sublist (xs.map Prod.fst) := List.filter_sublist.map _

private theorem trim_mem {A : Type} [DecidableEq A] (xs : List (A × Bool)) (a : A) :
    a ∈ trim xs ↔ a ∈ xs.map Prod.fst := by
  constructor
  · intro h; exact (trim_sublist xs).subset h
  · intro h
    by_cases hm : a ∈ marked xs
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
      obtain ⟨hp,ht⟩ := List.mem_filter.mp hp
      exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,by simp [ht]⟩,rfl⟩
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,by simp [List.contains_iff_mem,hm]⟩,rfl⟩

private theorem filter_trim_aux {A : Type} [DecidableEq A] (xs : List (A × Bool)) (req : List A)
    (h : ∀ a ∈ marked xs, a ∈ req) :
    ((xs.filter fun p => p.2 || !(req.contains p.1)).map Prod.fst).filter (fun a => req.contains a) = marked xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    have ht : ∀ a ∈ marked xs, a ∈ req := by
      intro a ha
      apply h
      simp only [marked] at ha ⊢
      cases e : p.2 <;> simp only [List.filter_cons,e,↓reduceIte,Bool.false_eq_true,List.map_cons,List.mem_cons] <;> tauto
    have hi := ih ht
    simp [marked] at hi
    cases e : p.2
    · by_cases hm : p.1 ∈ req <;> simp [marked,e,List.contains_iff_mem,hm,hi]
    · have hp : p.1 ∈ req := h p.1 (by simp [marked,e])
      simp [marked,e,List.contains_iff_mem,hp,hi]

private theorem filter_trim {A : Type} [DecidableEq A] (xs : List (A × Bool)) :
    (trim xs).filter (fun a => (marked xs).contains a) = marked xs :=
  filter_trim_aux xs (marked xs) (fun _ h => h)

private theorem filter_dedup {A : Type} [DecidableEq A] (xs : List A) (f : A → Bool)
    (hn : (xs.filter f).Nodup) : xs.dedup.filter f = xs.filter f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases hf : f a
    · have htail : (xs.filter f).Nodup := by simpa [hf] using hn
      by_cases hm : a ∈ xs <;> simp [List.dedup_cons,hm,hf,ih htail]
    · have hn' : a ∉ xs.filter f ∧ (xs.filter f).Nodup := by simpa [hf] using hn
      have hm : a ∉ xs := fun h => hn'.1 (List.mem_filter.mpr ⟨h,hf⟩)
      simp [List.dedup_cons,hm,hf,ih hn'.2]

/-- The selected endpoint subsequence is preserved literally; all visits
are preserved as a set; only repeated occurrences are removed. -/
theorem normalize_spec {A : Type} [DecidableEq A] (xs : List (A × Bool)) (hn : (marked xs).Nodup) :
    (normalize xs).Nodup ∧ (normalize xs).Sublist (xs.map Prod.fst) ∧
      (marked xs).Sublist (normalize xs) ∧ (∀ a, a ∈ normalize xs ↔ a ∈ xs.map Prod.fst) := by
  have h := filter_trim xs
  have e := filter_dedup (trim xs) (fun a => (marked xs).contains a) (by rwa [h])
  refine ⟨List.nodup_dedup _, (List.dedup_sublist _).trans (trim_sublist xs),?_,?_⟩
  · rw [← h,← e]
    exact List.filter_sublist
  · intro a
    rw [normalize,List.mem_dedup,trim_mem]

/-- Tag each prescribed departure, concatenating the intervening lists of
interior occurrences. The final depot is implicit. -/
def tagBlocks {A : Type} (req : List A) (parts : List (List A)) : List (A × Bool) :=
  (req.zip parts).flatMap fun p => (p.1,true) :: p.2.map (fun a => (a,false))

theorem tagBlocks_time : ComputableInPolyTime (fun z : List ℕ × List (List ℕ) => tagBlocks z.1 z.2)
    (encProd citiesEnc blocksEnc) tokensEnc := by
  have h := (zip encUnary citiesEnc).comp ((fst citiesEnc blocksEnc).prod (snd citiesEnc blocksEnc))
  let q := snd (encProd citiesEnc blocksEnc) (encProd encUnary citiesEnc)
  have t := (ComputableInPolyTime.cons tokenEnc).comp ((q.fst'.prod (const true)).prod ((map (id'.prod (const false))).comp q.snd'))
  exact flatMapWithInput h t

theorem marked_tagBlocks {A : Type} (req : List A) (parts : List (List A))
    (hl : req.length = parts.length) : marked (tagBlocks req parts) = req := by
  induction req generalizing parts with
  | nil => rfl
  | cons a req ih =>
    cases parts with
    | nil => simp at hl
    | cons b parts =>
      have hh : (b.map (fun a : A => (a,false))).filter Prod.snd = [] := by simp
      simp [tagBlocks,marked,hh] at *
      exact ih parts hl

/-- Executable ordered tour from a list of path interiors, one for each
ordered required departure. -/
def joinParts {A : Type} [DecidableEq A] (req : List A) (parts : List (List A)) : List A := normalize (tagBlocks req parts)

theorem joinParts_time : ComputableInPolyTime (fun z : List ℕ × List (List ℕ) => joinParts z.1 z.2)
    (encProd citiesEnc blocksEnc) citiesEnc := normalize_time.comp tagBlocks_time

/-- The selected first departure cannot be removed by the deduplication. -/
theorem normalize_first {A : Type} [DecidableEq A] (r : A) (xs : List (A × Bool))
    (hn : (marked ((r,true)::xs)).Nodup) : ∃ ys, normalize ((r,true)::xs) = r::ys := by
  have hn' : (r::marked xs).Nodup := by simpa [marked] using hn
  have h : r ∉ marked xs := (List.nodup_cons.mp hn').1
  let tail := (xs.filter fun p => p.2 || !(marked ((r,true)::xs)).contains p.1).map Prod.fst
  have hr : r ∉ tail := by
    intro hh
    obtain ⟨p,hp,e⟩ := List.mem_map.mp hh
    obtain ⟨hp,ht⟩ := List.mem_filter.mp hp
    have he : p.2 = true := by simpa [marked,e] using ht
    exact h (List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,he⟩,e⟩)
  have he : trim ((r,true)::xs) = r::tail := by simp [trim,tail]
  rw [normalize,he,List.dedup_cons_of_notMem hr]
  exact ⟨_,rfl⟩

/-- The actual concatenation of the lists contains the corresponding
oriented route departures, prior to shortcutting. -/
def departures {A : Type} (req : List A) (parts : List (List A)) : List A :=
  (req.zip parts).flatMap fun p => p.1 :: p.2

theorem tagged_departures {A : Type} (req : List A) (parts : List (List A)) :
    (tagBlocks req parts).map Prod.fst = departures req parts := by
  simp [tagBlocks,departures,List.map_flatMap,Function.comp_def]

section Metric
variable {V : Type} [Fintype V] [DecidableEq V]
variable {d : V → V → ℚ} {r : V} {req : List V} {parts : List (List V)}

/-- A witness for an oriented walk per prescribed pair, encoded by its
interior occurrences; immediate or coincident endpoints need no interior.
The departure is retained even when the path stays put at that vertex. -/
inductive PartRoutes : List (V × V) → List (List V) → Finset V → (V × V → ℕ) → Prop
  | nil : PartRoutes [] [] ∅ 0
  | cons {s t : V} {mid : List V} {ps : List (V × V)} {is : List (List V)}
      {W : Finset V} {k n : V × V → ℕ}
      (p : Trace (pairs V) s t (s::mid) k) (tail : PartRoutes ps is W n) :
      PartRoutes ((s,t)::ps) (mid::is) (visited (s::mid) t ∪ W) (k+n)

theorem PartRoutes.paths {ps : List (V × V)} {is : List (List V)} {W : Finset V} {n : V × V → ℕ}
    (p : PartRoutes ps is W n) : Paths (pairs V) ps W n := by
  induction p with
  | nil => exact Paths.nil
  | cons h _ ih => exact Paths.cons (Or.inl h.walk) ih

theorem blocks_trace {s t : V} {as : List V} {is : List (List V)} {W : Finset V} {n : V × V → ℕ}
    (p : PartRoutes (chain s as t) is W n) :
      (s::as).length = is.length ∧ Trace (pairs V) s t (departures (s::as) is) n ∧
      visited (departures (s::as) is) t = W := by
  induction as generalizing s is W n with
  | nil =>
    cases p with
    | cons h tail =>
      cases tail
      exact ⟨rfl,by simpa [departures] using h,by simp [departures]⟩
  | cons a as ih =>
    cases p with
    | cons h tail =>
      obtain ⟨hlen,ht,hvis⟩ := ih tail
      refine ⟨by simpa using congrArg Nat.succ hlen, by simpa [departures] using h.append ht,?_⟩
      simp only [departures,List.zip_cons_cons,List.flatMap_cons]
      rw [← hvis]
      have ha := ht.walk.start
      simp only [visited,mem_insert,List.mem_toFinset,departures] at ha
      ext v
      simp only [visited,mem_insert,List.mem_toFinset,List.mem_append,mem_union,departures]
      by_cases he : v = a
      · subst v; tauto
      · tauto

/-- The computed normalization is a simple ordered cycle, with exactly
the union of all path visits, and no greater metric travel. -/
theorem joinParts_spec (hm : Split.Metric d) (hd : (r::req).Nodup)
    {W : Finset V} {n : V × V → ℕ} (p : PartRoutes (cycle r req) parts W n) :
    ∃ ys k, joinParts (r::req) parts = r::ys ∧
      Trace (pairs V) r r (r::ys) k ∧ req.Sublist ys ∧
      (r::ys).Nodup ∧ (r::ys).toFinset = W ∧ travel d k ≤ travel d n := by
  obtain ⟨hlen,ht,hvis⟩ := blocks_trace p
  have hreq := marked_tagBlocks (r::req) parts hlen
  obtain ⟨hn,hs,hsub,hmem⟩ := normalize_spec (tagBlocks (r::req) parts) (by rwa [hreq])
  rw [tagged_departures] at hs hmem
  have hhead : ∃ ys, joinParts (r::req) parts = r::ys := by
    cases parts with
    | nil => simp at hlen
    | cons a parts =>
      unfold joinParts tagBlocks
      simp only [List.zip_cons_cons,List.flatMap_cons,List.cons_append]
      apply normalize_first
      simpa only [tagBlocks,List.zip_cons_cons,List.flatMap_cons,List.cons_append] using (show (marked (tagBlocks (r::req) (a::parts))).Nodup by simpa [hreq] using hd)
  obtain ⟨ys,hy⟩ := hhead
  change (normalize (tagBlocks (r::req) parts)) = r::ys at hy
  rw [hy] at hn hs hsub hmem
  rw [hreq] at hsub
  have hsub' : req.Sublist ys := List.Sublist.of_cons_cons hsub
  obtain ⟨k,hp,hk⟩ := Ordered.shortcut hm ht hs
  simp only [List.headD_cons,hm.self,zero_add] at hk hp
  refine ⟨ys,k,hy,hp,hsub',hn,?_,hk⟩
  rw [← hvis]
  ext v
  simp only [List.mem_toFinset,visited,mem_insert]
  rw [hmem]
  constructor
  · tauto
  · intro h
    rcases h with rfl|h
    · exact (hmem v).mp (by simp)
    · exact h

end Metric

/-! The encoded Li multipath interface, and the complete native ordered
post-processing algorithm. The external solver is assumed only for its
prescribed-pair theorem, not any ordered-tour interface. -/
abbrev MatrixTape := List (List ℚ)
abbrev matrixEnc := encList (encList encRat)
abbrev OrderedInput := ℕ × (MatrixTape × (List ℚ × List ℕ))
abbrev orderedEnc := encProd encUnary (encProd matrixEnc (encProd (encList encRat) citiesEnc))
abbrev MultiInput := ℕ × (MatrixTape × (List ℚ × List (ℕ × ℕ)))
abbrev multiEnc := encProd encUnary (encProd matrixEnc (encProd (encList encRat) (encList (encProd encUnary encUnary))))
abbrev MultiSolver := MultiInput → List (List ℕ)

def pairTape (p : OrderedInput) : MultiInput :=
  let rs := p.2.2.2
  (p.1,(p.2.1,(p.2.2.1,rs.zip (rs.drop 1 ++ [rs.getD 0 0]))))

theorem pairTape_time : ComputableInPolyTime pairTape orderedEnc multiEnc := by
  let x := id' (encIn := orderedEnc)
  let rs := x.snd'.snd'.snd'
  have t := listDropWithInput rs (const 1)
  have h := listGetDWithInput rs (const 0) 0
  have l := (ComputableInPolyTime.cons encUnary).comp (h.prod (const []))
  have z := (zip encUnary encUnary).comp (rs.prod ((listAppend encUnary).comp (t.prod l)))
  exact x.fst'.prod (x.snd'.fst'.prod (x.snd'.snd'.fst'.prod z))

def orderedRun (solve : MultiSolver) (p : OrderedInput) : List ℕ :=
  joinParts p.2.2.2 (solve (pairTape p))

theorem orderedRun_time {solve : MultiSolver} (hs : ComputableInPolyTime solve multiEnc blocksEnc) :
    ComputableInPolyTime (orderedRun solve) orderedEnc citiesEnc :=
  joinParts_time.comp ((id' (encIn := orderedEnc)).snd'.snd'.snd'.prod (hs.comp pairTape_time))

def packOrder {N : ℕ} (d : Fin N → Fin N → ℚ) (π : Fin N → ℚ) (rs : List (Fin N)) : OrderedInput :=
  (N,(List.ofFn (fun a : Fin N => List.ofFn (d a)),(List.ofFn π,rs.map Fin.val)))

def packMulti {N : ℕ} (d : Fin N → Fin N → ℚ) (π : Fin N → ℚ) (ps : List (Fin N × Fin N)) : MultiInput :=
  (N,(List.ofFn (fun a : Fin N => List.ofFn (d a)),(List.ofFn π,ps.map (fun p => (p.1.val,p.2.val)))))

private theorem chain_zip {A : Type} (s t : A) (xs : List A) :
    chain s xs t = (s::xs).zip (xs ++ [t]) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp [chain,ih]

theorem pairTape_pack {N : ℕ} (d : Fin N → Fin N → ℚ) (π : Fin N → ℚ) (r : Fin N) (req : List (Fin N)) :
    pairTape (packOrder d π (r::req)) = packMulti d π (cycle r req) := by
  simp only [pairTape,packOrder,packMulti,cycle,chain_zip,List.map_cons,List.drop_succ_cons,List.drop_zero,List.getD_cons_zero]
  have he {A B : Type} (f : A → B) (xs ys : List A) :
      (xs.map f).zip (ys.map f) = (xs.zip ys).map (fun p => (f p.1,f p.2)) := by
    induction xs generalizing ys with
    | nil => simp
    | cons a xs ih => cases ys <;> simp [ih]
  have hh := he Fin.val (r::req) (req++[r])
  simp only [List.map_append,List.map_cons,List.map_nil] at hh
  rw [hh]

/-- The required external computational form of Li's bounded-pair result.
All paths are oriented along the given endpoint pair; only their interior
occurrences need to be returned. Comparison is to all feasible families. -/
def MultiCorrect (α : ℚ) (k : ℕ) (solve : MultiSolver) : Prop :=
  ∀ (N : ℕ) (d : Fin N → Fin N → ℚ) (π : Fin N → ℚ) (ps : List (Fin N × Fin N)),
    Split.Metric d → (∀ v, 0 ≤ π v) → ps.length ≤ k →
    ∃ (parts : List (List (Fin N))) (W : Finset (Fin N)) (n : Fin N × Fin N → ℕ),
      solve (packMulti d π ps) = parts.map (List.map Fin.val) ∧ PartRoutes ps parts W n ∧
      ∀ U m, Paths (pairs (Fin N)) ps U m → value (pairCost d) π W n ≤ α*value (pairCost d) π U m

private theorem marked_map {A B : Type} (f : A → B) (xs : List (A × Bool)) :
    marked (xs.map (fun p => (f p.1,p.2))) = (marked xs).map f := by
  simp [marked,List.filter_map,List.map_map,Function.comp_def]

private theorem normalize_map {A B : Type} [DecidableEq A] [DecidableEq B]
    (f : A → B) (hf : Function.Injective f) (xs : List (A × Bool)) :
    normalize (xs.map (fun p => (f p.1,p.2))) = (normalize xs).map f := by
  rw [normalize,trim,marked_map,List.filter_map,List.map_map]
  simp [List.mem_map,Function.comp_def,hf.eq_iff,normalize,trim]
  simpa only [List.map_map,Function.comp_def] using
    List.dedup_map_of_injective hf ((xs.filter (fun x => x.2 || !decide (x.1 ∈ marked xs))).map Prod.fst)

private theorem tagBlocks_map {A B : Type} (f : A → B) (rs : List A) (parts : List (List A)) :
    tagBlocks (rs.map f) (parts.map (List.map f)) = (tagBlocks rs parts).map (fun p => (f p.1,p.2)) := by
  induction rs generalizing parts with
  | nil => rfl
  | cons a rs ih =>
    cases parts with
    | nil => rfl
    | cons b parts => simp [tagBlocks,List.map_map,Function.comp_def] at *; rw [ih]

/-- Actual ordered algorithm with one external multipath solver call,
explicit route reconstruction, and checked polynomial-time complexity. -/
theorem orderedRun_spec {α : ℚ} {k : ℕ} {solve : MultiSolver} (hs : MultiCorrect α k solve)
    {N : ℕ} (d : Fin N → Fin N → ℚ) (π : Fin N → ℚ) (r : Fin N) (req : List (Fin N))
    (hm : Split.Metric d) (hp : ∀ v, 0 ≤ π v) (hd : (r::req).Nodup) (hk : (r::req).length ≤ k) :
    ∃ (ys : List (Fin N)) (W : Finset (Fin N)) (n : Fin N × Fin N → ℕ),
      orderedRun solve (packOrder d π (r::req)) = (r::ys).map Fin.val ∧
      Trace (pairs (Fin N)) r r (r::ys) n ∧ req.Sublist ys ∧
      (r::ys).Nodup ∧ (r::ys).toFinset = W ∧
      ∀ U m, Simple r req U m → value (pairCost d) π W n ≤ α * value (pairCost d) π U m := by
  have hlen : (cycle r req).length ≤ k := by simpa [cycle,chain_length] using hk
  obtain ⟨parts,W,n,hout,hparts,hcost⟩ := hs N d π (cycle r req) hm hp hlen
  obtain ⟨ys,m,hjoin,htrace,hsub,hnd,hvis,hc⟩ := joinParts_spec hm hd hparts
  refine ⟨ys,W,m,?_,htrace,hsub,hnd,hvis,?_⟩
  · rw [orderedRun,pairTape_pack,hout]
    change joinParts ((r::req).map Fin.val) (parts.map (List.map Fin.val)) = _
    rw [joinParts,tagBlocks_map,normalize_map Fin.val Fin.val_injective]
    change (joinParts (r::req) parts).map Fin.val = _
    rw [hjoin]
  · intro U q hq
    exact (value_le_of_travel hc π W).trans (hcost U q hq.paths)

/-- The external algorithmic transfer statement of Li in the exact
rational tape model. The ordered part is deliberately not in its contract. -/
def LiMultiTransfer (k : ℕ) : Prop :=
  ∀ (α κ : ℚ), 0 < κ → ∀ A : RuntimeInputV9.Input → RuntimePipeline.Output,
    ComputableInPolyTime A RuntimeInputV9.inputEnc RuntimePipeline.outputEnc →
    (∀ p (h : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p h) →
      RuntimePipeline.Correct p h (A p) α) →
    ∃ B : MultiSolver, MultiCorrect (α+κ) k B ∧ ComputableInPolyTime B multiEnc blocksEnc

/-- The latest manuscript's exact strict ratio for ordered routing,
composed with any certified actual strict vertex algorithm and Li's
multipath-only computational transfer. No ordered-tour oracle remains. -/
theorem uniform_ordered_from_vertex {ε : ℚ} (hε : 0 < ε) {k : ℕ}
    (li : LiMultiTransfer k) {A : RuntimeInputV9.Input → RuntimePipeline.Output}
    (ht : ComputableInPolyTime A RuntimeInputV9.inputEnc RuntimePipeline.outputEnc)
    (hA : ∀ p (h : RuntimeInputV9.Valid p), Connected (RuntimeInputV9.typedGraph p h) →
      RuntimePipeline.Correct p h (A p) (3/2-ε^3/16)) :
    ∃ solve : MultiSolver, ComputableInPolyTime (orderedRun solve) orderedEnc citiesEnc ∧
      ∀ (N : ℕ) (d : Fin N → Fin N → ℚ) (π : Fin N → ℚ) (r : Fin N) (req : List (Fin N)),
        Split.Metric d → (∀ v, 0 ≤ π v) → (r::req).Nodup → (r::req).length ≤ k →
        ∃ (ys : List (Fin N)) (W : Finset (Fin N)) (n : Fin N × Fin N → ℕ),
          orderedRun solve (packOrder d π (r::req)) = (r::ys).map Fin.val ∧
          Trace (pairs (Fin N)) r r (r::ys) n ∧ req.Sublist ys ∧
          (r::ys).Nodup ∧ (r::ys).toFinset = W ∧
          ∀ U m, Simple r req U m → value (pairCost d) π W n ≤ (3/2-ε^3/24) * value (pairCost d) π U m := by
  obtain ⟨solve,hs,hsTime⟩ := li (3/2-ε^3/16) (ε^3/48) (by positivity) A ht hA
  rw [TwoBudgets.routing_loss] at hs
  exact ⟨solve,orderedRun_time hsTime,fun _ d π r req => orderedRun_spec hs d π r req⟩

#print axioms normalize_spec
#print axioms joinParts_time
#print axioms joinParts_spec
#print axioms orderedRun_time
#print axioms orderedRun_spec
#print axioms uniform_ordered_from_vertex
end PCTSP.RuntimeOrdered
