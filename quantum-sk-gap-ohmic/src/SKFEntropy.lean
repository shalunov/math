module
public import SKFTracks

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


theorem step_tame (h : controlledLog C F) (l : controlledLog B G)
    (g : Tame (fun y => G y - F y)) (p : 0 ≤ d) (s : ℝ) :
    Tame (fun x => massStep d s G x - massStep d s F x) := by
  obtain ⟨_,b,a⟩ := g
  refine ⟨(heat_step_bound l s p).1.sub (heat_step_bound h s p).1,b,fun x => ?_⟩
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (step_shift_order l h p le_rfl
    (fun y => sub_le_iff_le_add'.mp (abs_le.mp (a _)).2)),
    sub_le_iff_le_add'.mpr (step_shift_order h l p le_rfl
      (fun y => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (a _)).2))⟩

theorem transport_jensen (h : controlledLog C F) (l : controlledLog B G)
    (g : Tame (fun y => G y - F y)) (p : d ∈ Set.Icc (0:ℝ) 1) (s x : ℝ) :
    transportCell F d s (fun y => G y - F y) x ≤ massStep d s G x - massStep d s F x ∧
    Real.exp (massStep d s G x - massStep d s F x) ≤
      transportCell F d s (fun y => Real.exp (G y - F y)) x := by
  have := heat_draw_prob h d s x
  rw [←draw_heat h.1,←draw_heat l.1,tilt_difference (heat_light_one l _ _) (heat_light_one h _ _)]
  obtain ⟨m,b,a⟩ := g
  exact log_draw_pair (tame_light (heatDraw F d s x) (f:=fun z => G (x+s*z)-F (x+s*z))
    ⟨m.comp (measurable_const.add (measurable_const.mul measurable_id)),b,fun _ => a _⟩) p

theorem march_sandwich (h : controlledLog C F) (l : controlledLog B G)
    (g : Tame (fun y => G y - F y)) (p : inMass w) (s : ℝ) (i : ℕ) :
    let Δ := heatTower w (fun _ => s) i G 0 - heatTower w (fun _ => s) i F 0
    (∫ y, G y - F y ∂march w s i F) ≤ Δ ∧
    Real.exp Δ ≤ ∫ y, Real.exp (G y - F y) ∂march w s i F := by
  induction i generalizing C B F G with
  | zero =>
    dsimp only [heatTower,march,Nat.rec,id]
    simp
  | succ i ih =>
    have a := heat_step_bound h s (p i).1
    have b := heat_step_bound l s (p i).1
    have v := step_tame h l g (p i).1 s
    have z := ih a b v
    let μ := march w s i (massStep (w i) s F)
    have : IsProbabilityMeasure μ := march_prob a (fun _ => (p _).1) s i
    have j := (advance_facts h (p i).1 s μ).2
    have q := transport_jensen h l g (p i) s
    rw [march_succ,j _ g,j _ (tame_exp g)]
    exact ⟨(integral_mono (tame_int (transport_tame h (p i).1 s g))
      (tame_int v) (fun x => (q x).1)).trans z.1,
      z.2.trans (integral_mono (tame_int (tame_exp v))
        (tame_int (transport_tame h (p i).1 s (tame_exp g))) (fun x => (q x).2))⟩

theorem perturb_control (h : controlledLog C F) (a : Tame G) :
    ∃ B, controlledLog B (fun y => F y + G y) := by
  obtain ⟨m,b,u⟩ := a
  exact ⟨C+b,h.1.add m,fun y => (abs_add_le _ _).trans (by linarith [h.2 y,u y])⟩

theorem march_insert (h : controlledLog C F) (g : Tame G) (p : inMass w) (s : ℝ) (i : ℕ) :
    let Δ := heatTower w (fun _ => s) i (fun y => F y+G y) 0 - heatTower w (fun _ => s) i F 0
    (∫ y, G y ∂march w s i F) ≤ Δ ∧
    Real.exp Δ ≤ ∫ y, Real.exp (G y) ∂march w s i F := by
  obtain ⟨_,b⟩ := perturb_control h g
  simpa only [add_sub_cancel_left] using march_sandwich h b (by simpa using g) p s i

-- REPORTS
end SK
end
end
#check SK.step_tame
#print axioms SK.step_tame
#check SK.transport_jensen
#print axioms SK.transport_jensen
#check SK.march_sandwich
#print axioms SK.march_sandwich
#check SK.perturb_control
#print axioms SK.perturb_control
#check SK.march_insert
#print axioms SK.march_insert
