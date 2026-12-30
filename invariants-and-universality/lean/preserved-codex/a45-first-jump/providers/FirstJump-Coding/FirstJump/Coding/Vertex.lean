import FirstJump.Coding.Schedule

/-! The first parameter here is the stream of bits to code. The second
parameter supplies the samples. They need not be independent. -/
open Filter
open InvariantsUniversality.JPCube (Cantor)
open scoped Topology Classical
noncomputable section
namespace FirstJump.Coding

def draw (S : Schedule) (d : ℕ) (t : Cantor) : Word (S d).width :=
  fun i => t (pos S d + i.val)

def mark (S : Schedule) (d : ℕ) (p : Cantor × Cantor) : ℕ :=
  Nat.pair ((S d).pick (draw S d p.2)) (p.1 d).toNat

def limit (S : Schedule) (p : Cantor × Cantor) : Cantor :=
  fun i => decide (i.unpair.2 = mark S i.unpair.1 p)

def stage (S : Schedule) (d : ℕ) (p : Cantor × Cantor) : Cantor :=
  fun i => if i.unpair.1 < d then limit S p i else false

def state (S : Schedule) (d : ℕ) (p : Cantor × Cantor) : State :=
  (stage S d p, p.1 d)

theorem limit_pair (S : Schedule) (p : Cantor × Cantor) (d a : ℕ) :
    limit S p (Nat.pair d a) = true ↔ a = mark S d p := by
  simp [limit]

theorem unique_mark (S : Schedule) (p : Cantor × Cantor) (d : ℕ) :
    ∃! a, limit S p (Nat.pair d a) = true :=
  ⟨_, (limit_pair _ _ _ _).mpr rfl, fun _ => (limit_pair _ _ _ _).mp⟩

theorem stage_zero (S : Schedule) (p : Cantor × Cantor) :
    stage S 0 p = fun _ => false := by funext i; simp [stage]

theorem stage_pair (S : Schedule) (p : Cantor × Cantor) (d k a : ℕ) :
    stage S d p (Nat.pair k a) = true ↔ k < d ∧ a = mark S k p := by
  simp [stage, limit]

theorem stage_next (S : Schedule) (d : ℕ) (p : Cantor × Cantor) :
    stage S (d+1) p = child d (state S d p) ((S d).pick (draw S d p.2)) := by
  funext i
  rw [← Nat.pair_unpair i]
  generalize i.unpair.1 = k
  generalize i.unpair.2 = a
  apply Bool.eq_iff_iff.mpr
  change stage S (d+1) p (Nat.pair k a) = true ↔
    (if Nat.pair k a = Nat.pair d (mark S d p) then true else
      stage S d p (Nat.pair k a)) = true
  simp only [stage_pair, Nat.pair_eq_pair]
  by_cases eq : k = d
  · subst k
    simp [stage_pair]
  · simp [eq, stage_pair, show k < d + 1 ↔ k < d by omega]

theorem stage_mem (S : Schedule) (d : ℕ) (p : Cantor × Cantor) :
    stage S d p ∈ (layer S d).parents := by
  induction d with
  | zero => rw [stage_zero]; exact Finset.mem_singleton_self _
  | succ d ih =>
    rw [stage_next, layer, Layer.advance]
    refine Finset.mem_image.mpr ⟨(state S d p, draw S d p.2), ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨ih, Finset.mem_univ _⟩, Finset.mem_univ _⟩
    · rw [layer_depth]

theorem state_mem (S : Schedule) (d : ℕ) (p : Cantor × Cantor) :
    state S d p ∈ states S d :=
  Finset.mem_product.mpr ⟨stage_mem _ _ _, Finset.mem_univ _⟩

theorem stage_finite (S : Schedule) (d : ℕ) : (Set.range (stage S d)).Finite :=
  (layer S d).parents.finite_toSet.subset (Set.range_subset_iff.mpr (stage_mem _ _))

theorem continuous_draw (S : Schedule) (d : ℕ) : Continuous (draw S d) :=
  continuous_pi fun i => continuous_apply (pos S d + i.val)

theorem continuous_mark (S : Schedule) (d : ℕ) : Continuous (mark S d) :=
  (continuous_of_discreteTopology (f := fun q : Word (S d).width × Bool =>
    Nat.pair ((S d).pick q.1) q.2.toNat)).comp
      (((continuous_draw S d).comp continuous_snd).prodMk
        ((continuous_apply d).comp continuous_fst))

theorem continuous_limit (S : Schedule) : Continuous (limit S) :=
  continuous_pi fun i =>
    (continuous_of_discreteTopology (f := fun k : ℕ => decide (i.unpair.2 = k))).comp
      (continuous_mark S i.unpair.1)

theorem continuous_stage (S : Schedule) (d : ℕ) : Continuous (stage S d) := by
  refine continuous_pi fun i => ?_
  by_cases h : i.unpair.1 < d
  · simp only [stage, h, ite_true]
    exact (continuous_apply i).comp (continuous_limit S)
  · simp only [stage, h, ite_false]
    exact continuous_const

theorem stage_tendsto (S : Schedule) (p : Cantor × Cantor) :
    Tendsto (fun d => stage S d p) atTop (𝓝 (limit S p)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact (tendsto_const_nhds (x := limit S p i)).congr'
    ((eventually_gt_atTop i.unpair.1).mono fun _ hi => (ite_eq_left hi).symm)

def Agree (m : ℕ) (t u : Cantor) : Prop := ∀ k < m, t k = u k

theorem state_eq {S : Schedule} {d : ℕ} {c t c' u : Cantor}
    (hc : Agree (d+1) c c') (ht : Agree (pos S d) t u) :
    state S d (c,t) = state S d (c',u) := by
  refine Prod.ext ?_ (hc d (by omega))
  change stage S d (c,t) = stage S d (c',u)
  funext i
  by_cases k : i.unpair.1 < d
  · have hd : draw S i.unpair.1 t = draw S i.unpair.1 u := by
      funext j
      apply ht
      apply lt_of_lt_of_le _ (pos_mono S k)
      rw [pos_next]
      exact Nat.add_lt_add_left j.isLt _
    have hm : mark S i.unpair.1 (c,t) = mark S i.unpair.1 (c',u) := by
      simp only [mark, hd, hc i.unpair.1 (by omega)]
    rw [stage, stage, ite_eq_left k, ite_eq_left k]
    exact congrArg (fun a => decide (i.unpair.2 = a)) hm
  · simp only [stage, k, ite_false]

end FirstJump.Coding
