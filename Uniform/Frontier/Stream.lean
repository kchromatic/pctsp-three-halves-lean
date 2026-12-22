module

public import Uniform.Frontier.Records

@[expose] public section


/-!
Repeated extraction of variable-width records with no separator and no
offset table. The i-th read starts after dropping the first i records.
Rescans are charged by tabulation over the unary count. The only state of
each nested loop is a suffix of the original stream.
-/
namespace WTAP.Frontier.Raw
open WTAP.Time Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type}

def skip (r : Reader α) (n : ℕ) (x : Tape) := (r n x).2

def many (r : Reader α) (n m : ℕ) (x : Tape) : List α × Tape :=
  ((List.range m).map fun i => (r n ((skip r n)^[i] x)).1, (skip r n)^[m] x)

theorem many_succ (r : Reader α) (n m : ℕ) (x : Tape) :
    many r n (m+1) x = ((r n x).1 :: (many r n m (r n x).2).1,
      (many r n m (r n x).2).2) := by
  simp only [many,List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_def,
    Function.iterate_succ_apply,Function.iterate_zero_apply]
  rfl

theorem many_read {m : ℕ} (r : Reader α) (n : ℕ) (f : Fin m → Tape) (g : Fin m → α)
    (h : ∀ i x, r n (f i ++ x) = (g i,x)) (x : Tape) :
    many r n m (concat f ++ x) = (List.ofFn g,x) := by
  induction m with
  | zero => simp [many,concat]
  | succ m ih =>
    have step : concat f ++ x = f 0 ++ (concat (fun i : Fin m => f i.succ) ++ x) := by
      simp [concat,List.ofFn_succ]
    simp only [step,many_succ,h,ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ),
      List.ofFn_succ]

variable {r : Reader α} {enc : α ↪ Tape} {γ : Type} {src : γ ↪ Tape}
    {n m : γ → ℕ} {x : γ → Tape}

theorem skip_time (hr : Costed r enc) (hs : Shrinks r)
    (hn : ComputableInPolyTime n src encUnary) (hm : ComputableInPolyTime m src encUnary)
    (hx : ComputableInPolyTime x src encBits) :
    ComputableInPolyTime (fun z => (skip r (n z))^[m z] (x z)) src encBits := by
  unfold Costed at hr
  exact iterateWith_of_bounded_growth (step := skip r) hn hm hx hr.snd' (.const 0)
    (fun z state => hs (n z) state)

theorem many_time (hr : Costed r enc) (hs : Shrinks r)
    (hn : ComputableInPolyTime n src encUnary) (hm : ComputableInPolyTime m src encUnary)
    (hx : ComputableInPolyTime x src encBits) :
    ComputableInPolyTime (fun z => many r (n z) (m z) (x z)) src
      (encProd (encList enc) encBits) := by
  have p := fst src encUnary
  have stream := skip_time hr hs (hn.comp p) (snd src encUnary) (hx.comp p)
  have last := skip_time hr hs hn hm hx
  unfold Costed at hr
  have row := hr.fst'.comp ((hn.comp p).prod stream)
  exact (listTabulate (g := fun z i => (r (n z) ((skip r (n z))^[i] (x z))).1) hm row).prod last

#print axioms many_read
#print axioms many_time
end WTAP.Frontier.Raw
