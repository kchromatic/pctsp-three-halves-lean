module

public import PCTSP.RoutingSelectV13

@[expose] public section

/-! Pair products, bounded words, and lifting the tape primitives to
operations with a shared input. -/
namespace PCTSP.RoutingReduction.Tape
open Model Ordered RuntimeOrdered
open RuntimeSubtour (packMatrix distRaw distRaw_time distRaw_pack)
open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier.Flow WTAP.Frontier.ParityCut
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {N k h w : ℕ} {d : Fin N → Fin N → ℚ} {π : Fin N → ℚ} {s : Fin N}
variable {ps qs rs : List (Fin N × Fin N)} {xs : Blocks (Fin N)} {D A : Finset (Fin N)}
variable {S : Solver (Fin N)} {F : Family (Fin N)} {G : GraphAlgo} {R : Root (Fin N)}

variable {α β γ : Type} {i : α ↪ List Bool} {j : β ↪ List Bool} {u : γ ↪ List Bool}

theorem over {l : α → List β} {f : α × β → γ}
    (hl : ComputableInPolyTime l i (encList j))
    (hf : ComputableInPolyTime f (encProd i j) u) :
    ComputableInPolyTime (fun x => (l x).map fun y => f (x,y)) i (encList u) :=
  mapWithInput (f := fun x y => f (x,y)) hl hf

theorem many {l : α → List β} {f : α × β → List γ}
    (hl : ComputableInPolyTime l i (encList j))
    (hf : ComputableInPolyTime f (encProd i j) (encList u)) :
    ComputableInPolyTime (fun x => (l x).flatMap fun y => f (x,y)) i (encList u) :=
  flatMapWithInput (f := fun x y => f (x,y)) hl hf

theorem keep {l : α → List β} {f : α × β → Bool}
    (hl : ComputableInPolyTime l i (encList j))
    (hf : ComputableInPolyTime f (encProd i j) encBool) :
    ComputableInPolyTime (fun x => (l x).filter fun y => f (x,y)) i (encList j) :=
  filterWithInput (test := fun x y => f (x,y)) hl hf

theorem push {x : α → β} {l : α → List β}
    (hx : ComputableInPolyTime x i j)
    (hl : ComputableInPolyTime l i (encList j)) :
    ComputableInPolyTime (fun a => x a :: l a) i (encList j) :=
  (cons j).comp (hx.prod hl)

theorem cross {x : α → List β} {y : α → List γ}
    (hx : ComputableInPolyTime x i (encList j)) (hy : ComputableInPolyTime y i (encList u)) :
    ComputableInPolyTime (fun a => (x a).product (y a)) i (encList (encProd j u)) := by
  let z := id' (encIn := encProd (encProd i j) u)
  exact many hx (over (hy.comp (fst i j)) (z.fst'.snd'.prod z.snd'))

theorem words_time (i : α ↪ List Bool) (k : ℕ) :
    ComputableInPolyTime (fun xs : List α => words xs k)
      (encList i) (encList (encList i)) := by
  induction k with
  | zero => exact const [[]]
  | succ k ih =>
    let z := id' (encIn := encProd (encProd (encList i) i) (encList i))
    exact push (const []) (many id' (over (ih.comp (fst _ i)) (push z.fst'.snd' z.snd')))

theorem product_map {δ : Type} (f : α → γ) (g : β → δ) (xs : List α) (ys : List β) :
    (xs.map f).product (ys.map g) = (xs.product ys).map (Prod.map f g) := by
  simp [List.product,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,Prod.map]

theorem words_map (f : α → β) (xs : List α) (k : ℕ) :
    words (xs.map f) k = (words xs k).map (List.map f) := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    simp [words,ih,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]

theorem words_len {xs ys : List α} (hy : ys ∈ words xs k) : ys.length ≤ k := by
  induction k generalizing ys with
  | zero => simp [words] at hy; simp [hy]
  | succ k ih =>
    rw [words] at hy
    rcases List.mem_cons.mp hy with rfl|hy
    · simp
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hy
    obtain ⟨zs,hz,rfl⟩ := List.mem_map.mp h
    simpa using ih hz

theorem over_eq {δ : Type} {xs : List α} {ys : List β} {p : α → β}
    {f : β → γ} {g : α → δ} {q : δ → γ} (he : ys = xs.map p)
    (h : ∀ a ∈ xs, f (p a) = q (g a)) :
    ys.map f = (xs.map g).map q := by
  rw [he,List.map_map,List.map_map]
  exact List.map_congr_left h

theorem flat_eq {δ : Type} {xs : List α} {ys : List β} {p : α → β}
    {f : β → List γ} {g : α → List δ} {q : δ → γ} (he : ys = xs.map p)
    (h : ∀ a ∈ xs, f (p a) = (g a).map q) :
    ys.flatMap f = (xs.flatMap g).map q := by
  subst ys
  rw [List.flatMap_map,List.map_flatMap]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons,h a (List.mem_cons_self (a := a) (l := xs))]
    rw [ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))]

end PCTSP.RoutingReduction.Tape
