import IU881BorelReadback
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}

variable {b : N M}

theorem appendD (v : Num A i) (z : Num A j) :
    Num A (fun t => extend (i t) (j t)) := v.lo.s.cp (z.cp v.hi)

theorem history_fork (G B : M.obj) (w : N M) (h : Level n a) :
    cellFork M (jointCell M G B a w) (jointCell M G B (extend a 0) w)
      (jointCell M G B (extend a 1) w) := by
  apply fork_intro
  · intro t
    simp only [jointCell,tapeMeet_spec,inputCell_spec,next_word h _ (Or.inl (rfl : (0 : N M) = 0)),
      next_word h _ (Or.inr (rfl : (1 : N M) = 1))]
    constructor
    · rintro ⟨⟨c,i⟩,z⟩
      unfold bit
      split
      · exact .inr ⟨⟨c,i,rfl⟩,z⟩
      · exact .inl ⟨⟨c,i,rfl⟩,z⟩
    rintro (⟨⟨c,i,_⟩,z⟩|⟨⟨c,i,_⟩,z⟩) <;> exact ⟨⟨c,i⟩,z⟩
  intro t v
  have g (b : N M) (r : b = 0 ∨ b = 1) (z : M.mem t (jointCell M G B (extend a b) w)) :
      b = bit (view M t) n :=
    ((next_word h _ r).mp ((inputCell_spec _ _).mp ((tapeMeet_spec _ _ _).mp z).1).2).2
  exact nz ((g _ (.inr rfl) v.2).trans (g _ (.inl rfl) v.1).symm)

theorem history_prediction (m : NativeFair M μ) (e : obstructs p G B) (w : N M) (h : Level n a) :
    prediction M G B μ a w = CutAdd M (prediction M G B μ (extend a 0) w)
      (prediction M G B μ (extend a 1) w) := by
  have c := cell_bounds m e a w
  have t (i) := prediction_spec m e i w
  have u := t (extend a 0)
  have v := t (extend a 1)
  have r := t a
  by_cases z : cellMass M G B μ w = M.empty
  · rw [(r.2.2.2.2.1 z).2,(u.2.2.2.2.1 z).2,(v.2.2.2.2.1 z).2,cut_add_zero (numerical_zero M)]
  have k := cutAdd_mem u.1 v.1
  have eq : CutMul M (cellMass M G B μ w)
      (CutAdd M (prediction M G B μ (extend a 0) w) (prediction M G B μ (extend a 1) w)) =
      jointMass M G B μ a w := by
    rw [cut_left_distrib c.1 u.1 v.1,u.2.2.2.1,v.2.2.2.1]
    exact (fork_mass m.1 (history_fork G B w h)
      (jointCell_borel e _ _) (jointCell_borel e _ _)).symm
  apply Eq.symm
  apply ratio_unique c z k _ eq
  apply mass_cancel c.1 z c.2.2.2.2 k (cutOne_mem M) (subId _)
  rw [eq,cut_mul_one c.1]
  exact c.2.2.2.1

theorem eventual_grid (d : PriceData M) {s : N M → M.obj}
    (t : tendsToCut M s (rawPrice d x.v)) (v : ∀ j, M.mem (s j) (NumberCuts M)) (m : N M) :
    ∃ n, ∀ j, n ≤ j → closeCuts M (rawPrice d x.v) (s j) (mesh m) := by
  let k := S m
  obtain ⟨i,_,b⟩ := bin_exists d k x
  obtain ⟨g,z⟩ := (clopenDiff_spec _ _ _).mp b
  have l : ∃ n, ∀ j, n ≤ j → M.sub (gridCut k i) (s j) := by
    rcases casesN i with rfl|⟨i,rfl⟩
    · rw [grid_zero]; exact ⟨0,fun _ _ => subNil _⟩
    obtain ⟨n,a⟩ := t.1 _ ((upper_next d k i _).mp g).2
    rw [grid_next]
    exact ⟨n,fun j r => rational_cut_below_positive (v j) (a _ r)⟩
  obtain ⟨n1,a⟩ := l
  have c : M.mem x.v (IU882.C M) := (M.power_spec _ _).mpr x.sub
  obtain ⟨n2,r⟩ := t.2 _ _ (grid_lt k i) (fun w => z ((upper_next _ _ _ _).mpr ⟨c,w⟩))
  refine ⟨plus n1 n2,fun j y => ?_⟩
  have upper : M.sub (s j) (gridCut k (S (S i))) := by
    rw [grid_next]; exact rational_not_mem (v j) (r _ (ll (leQ _ _) y))
  obtain ⟨p,q⟩ := bin_round d k i b
  have o := grid_mem k i
  have f := mesh_mem k
  have small := cut_add_increasing f f
  rw [mesh_half] at small
  rw [grid_step,grid_step,cut_add_assoc o f f,mesh_half] at upper
  exact ⟨subChain q (cut_add_mono o f (v j) (mesh_mem m) (a j (ll (leP _ _) y)) small),
    subChain upper (cut_add_mono o (mesh_mem m) (rawCut d x.v) (mesh_mem m) p (subId _))⟩

end IU881.Freeze
