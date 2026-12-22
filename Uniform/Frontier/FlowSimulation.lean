module

public import Uniform.Frontier.FlowCodec
public import Uniform.Frontier.FlowTime

@[expose] public section

/-!
The encoded machine returns the actual cut of the capacity-scaling
solver. Correctness requires a valid enumeration, while the time bound
holds on arbitrary inputs. Neither result assumes positive capacities,
simple edges or connectivity.
-/
namespace WTAP.Frontier.Flow
open WTAP.Time WTAP.Local.Separation

variable {V K : Type} {n m : ℕ} [LinearOrder V] [Fintype V] [DecidableEq K]
    (G : Graph V K) (w : K → ℕ) (v : V ≃ Fin n) (k : K ≃ Fin m)
    (s t : V) (F : TCut.Flow.Trace K) (d : ℕ)

/-- At the start of layer r the cursor is reachable within r expansions.
The fold appends exactly the missing suffix of the abstract reverse route. -/
private theorem back_spec (r : ℕ) (p : List Arc) (x : V)
    (hc : cursor (query G w v k s t) p = (v x).val)
    (hx : x ∈ TCut.Flow.reach G w (TCut.Flow.read F) d (keys k) s r) :
    ((List.range r).reverse.foldl (back (search G w v k s t F d)) p).reverse =
      p.reverse ++ (TCut.Flow.route G w (TCut.Flow.read F) d (keys k) s r x).map (arc k) := by
  induction r generalizing p x with
  | zero => simp [TCut.Flow.route]
  | succ r ih =>
    let A := TCut.Flow.reach G w (TCut.Flow.read F) d (keys k) s r
    let z := search G w v k s t F d
    rw [List.range_succ,List.reverse_append,List.foldl_append,TCut.Flow.route]
    have hb : back z p r =
        if x ∈ A then p else
          ((TCut.Flow.pred? G w (TCut.Flow.read F) d (keys k) A x).map (arc k)).elim p
            (fun a => a :: p) := by
      change cursor z.1 p = _ at hc
      unfold back
      dsimp only
      rw [hc]
      unfold z A
      simp only [reach_spec,mask_get,decide_eq_true_eq,pred_spec]
    rw [List.reverse_singleton,List.foldl_cons,List.foldl_nil,hb]
    dsimp only
    by_cases h : x ∈ A
    · rw [ite_eq_left h,ite_eq_left h]
      exact ih p x hc h
    · rw [ite_eq_right h,ite_eq_right h]
      obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ((Finset.mem_filter.mp hx).2.resolve_left h)
      have he : TCut.Flow.enters G w (TCut.Flow.read F) d A x a = true := List.find?_some ha
      have hs := (of_decide_eq_true he).1
      unfold A
      rw [ha]
      have hnext : cursor (query G w v k s t) (arc k a :: p) =
          (v (G.ends a.1 a.2)).val := endpoint_spec G w v k a
      simpa only [Option.map_some,Option.elim_some,List.reverse_cons,List.map_cons,
        List.append_assoc,List.singleton_append] using ih _ _ hnext hs

theorem route_spec
    (ht : t ∈ TCut.Flow.shore G w (TCut.Flow.read F) d (keys k) s) :
    route (search G w v k s t F d) =
      (TCut.Flow.route G w (TCut.Flow.read F) d (keys k) s (Fintype.card V) t).map (arc k) := by
  have h := back_spec G w v k s t F d (Fintype.card V) [] t rfl ht
  rw [card_eq v] at h ⊢
  exact h

theorem send_spec :
    send (query G w v k s t) (ledger k F) d =
      ledger k (TCut.Flow.step G w s t (keys k) d F) := by
  change (if (shore (search G w v k s t F d)).getD (v t).val false then
    (d,route (search G w v k s t F d)) :: ledger k F else ledger k F) = _
  simp only [shore_spec,mask_get,decide_eq_true_eq,TCut.Flow.step]

  split
  · next ht =>
    rw [route_spec G w v k s t F d ht]
    rfl
  · rfl

theorem repeat_spec (r : ℕ) :
    (List.replicate r d).foldl (send (query G w v k s t)) (ledger k F) =
      ledger k (TCut.Flow.repeatStep G w s t (keys k) d F r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ',List.foldl_append,List.foldl_cons,List.foldl_nil,ih,send_spec]
    rfl

variable [Fintype K]

theorem scale_spec (b : ℕ) :
    (scales m b).foldl (send (query G w v k s t)) (ledger k F) =
      ledger k (TCut.Flow.scale G w s t (keys k) b F) := by
  induction b generalizing F with
  | zero =>
    rw [show scales m 0 = List.replicate (2*m) 1 by simp [scales,List.range_succ]]
    rw [repeat_spec,TCut.Flow.scale,TCut.Flow.phase,card_eq k]
  | succ b ih =>
    have he : scales m (b+1) = List.replicate (2*m) (2^(b+1) : ℕ) ++ scales m b := by
      conv_lhs => rw [scales,List.range_succ,List.reverse_append]
      simp [scales]
    rw [he,List.foldl_append,repeat_spec,ih,TCut.Flow.scale,TCut.Flow.phase,card_eq k]

theorem result_spec :
    result (query G w v k s t) =
      ledger k (TCut.Flow.result G w s t (keys k) (width (encode G w v k))) := by
  change (scales (encode G w v k).2.length (width (encode G w v k))).foldl
    (send (query G w v k s t)) (ledger k []) = _
  rw [encode_length,scale_spec]
  rfl

theorem cut_spec :
    cut (query G w v k s t) =
      mask v (TCut.Flow.cut G w (keys k) (width (encode G w v k)) s t) := by
  rw [cut,result_spec]
  exact shore_spec G w v k s t _ 1

/-- Each pair of distinct vertices is separated at minimum cost. The
answer for equal vertices is immaterial to the T-cut algorithm. -/
theorem min_cut :
    ∃ ask, TCut.Correct (G.intCapacity w) ask ∧
      ∀ a b, cut (query G w v k a b) = mask v (ask a b) :=
  ⟨_,TCut.Flow.cut_correct G w (keys k) (mem_keys k) (width_spec G w v k),
    fun a b => cut_spec G w v k a b⟩

#print axioms cut_spec
#print axioms min_cut
end WTAP.Frontier.Flow
