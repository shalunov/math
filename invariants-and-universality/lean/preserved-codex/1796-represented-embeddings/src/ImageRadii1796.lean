import SumRecords1796

noncomputable section
namespace IU1796.WordHost
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension UniformSpace
open FixedCardinal FixedCardinal.SectionHost IU1796.Selector
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}}

variable {D E : Type*} [NormedAddCommGroup D] [NormedAddCommGroup E]

theorem radii {r : ℝ} (hr : 2 < r) (j : D →+ E) (hj : IsEmbedding j) :
    ∃ (q ε : ℚ) (m : ℕ), 0 < (ε : ℝ) ∧
    ∀ (x : D) (y : E), dist y (j x) ≤ ((m+2 : ℕ) : ℝ) * ε →
      (‖x‖ ≤ extent r m → ‖y‖ ≤ q) ∧ (‖y‖ ≤ q → ‖x‖ < 1) := by
  have b := Metric.ball_mem_nhds (0 : D) zero_lt_one
  rw [hj.nhds_eq_comap] at b
  obtain ⟨δ,hδ,sub⟩ := (Metric.nhds_basis_ball.comap j).mem_iff.mp b
  obtain ⟨q,hq,lq⟩ := exists_rat_btwn (half_pos hδ)
  obtain ⟨ρ,hρ,a⟩ := Metric.continuousAt_iff.mp
    (hj.continuous.continuousAt (x := 0)) _ (half_pos hq)
  obtain ⟨m,hm⟩ := IU179.smallRow hr hρ
  have pos : 0 < ((m+2 : ℕ) : ℝ) := by positivity
  obtain ⟨ε,hε,lε⟩ := exists_rat_btwn (div_pos (half_pos hq) pos)
  have tiny := (lt_div_iff₀' pos).mp lε
  refine ⟨q,ε,m,hε,fun x y d => ⟨fun h => ?_,fun h => ?_⟩⟩
  · have v := a (x := x) (by rw [dist_zero_right]; exact h.trans_lt hm)
    rw [map_zero,dist_zero_right] at v
    have w := dist_triangle y (j x) 0
    rw [dist_zero_right,dist_zero_right] at w
    linarith
  · have e : j x ∈ Metric.ball (j 0) δ := by
      rw [Metric.mem_ball,map_zero,dist_zero_right]
      have w := dist_triangle (j x) y 0
      rw [dist_zero_right,dist_zero_right] at w
      rw [dist_comm] at w
      linarith
    simpa only [Metric.mem_ball,dist_zero_right] using
      (show x ∈ Metric.ball (0 : D) 1 from sub e)

theorem sum_distance {n : ℕ} (x y : Fin n → D) {ε : ℝ} (h : ∀ i, dist (x i) (y i) ≤ ε) :
    dist (∑ i, x i) (∑ i, y i) ≤ (n : ℝ) * ε := by
  simp only [dist_eq_norm] at *
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans (by simp))

attribute [local instance] realSpace restricted codedSpace
variable {F : Subfield ℝ}

def NamedAdd {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℚ X]
    [NormedAddCommGroup Y] [NormedSpace ℚ Y] (P : IU1796.Presentation G Label.{u} X)
    (Q : IU1796.Presentation G Label.{u} Y) (S : Submodule F (Completion X))
    (T : Submodule F (Completion Y)) : Prop :=
  ∃ j : S →+ T, IsEmbedding j ∧ ∃ R : W.{u}, Own M R ∧
    ∀ x : S, ∀ z, Own M z → StreamPoint P x.val z → ∀ w, Own M w →
      (In G (pair z w) R ↔ StreamPoint Q (j x).val w)

def NamedSubspace {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℚ X]
    [NormedAddCommGroup Y] [NormedSpace ℚ Y] (P : IU1796.Presentation G Label.{u} X)
    (Q : IU1796.Presentation G Label.{u} Y) (S : Submodule F (Completion X))
    (T : Submodule F (Completion Y)) : Prop :=
  ∃ (U : Submodule F T) (j : S ≃L[F] U), ∃ R : W.{u}, Own M R ∧
    ∀ x : S, ∀ z, Own M z → StreamPoint P x.val z → ∀ w, Own M w →
      (In G (pair z w) R ↔ StreamPoint Q (j x).val.val w)

theorem NamedSubspace.additive {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℚ X]
    [NormedAddCommGroup Y] [NormedSpace ℚ Y] {P : IU1796.Presentation G Label.{u} X}
    {Q : IU1796.Presentation G Label.{u} Y} {S : Submodule F (Completion X)}
    {T : Submodule F (Completion Y)} (h : NamedSubspace P Q S T) : NamedAdd P Q S T := by
  obtain ⟨U,j,R,r,z⟩ := h
  exact ⟨U.subtype.toAddMonoidHom.comp j.toLinearEquiv.toLinearMap.toAddMonoidHom,
    IsEmbedding.subtypeVal.comp j.toHomeomorph.isEmbedding,R,r,z⟩

end IU1796.WordHost
