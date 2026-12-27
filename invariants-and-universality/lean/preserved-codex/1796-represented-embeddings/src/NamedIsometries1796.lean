import Closeness1796

/-! The selected quotient receives a presented space by an isometry.
A single owned graph reads the image of every point from any name for it. -/
noncomputable section
namespace IU1796.Selector
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal.SectionHost UniformSpace
universe u v
attribute [local instance] realSpace restricted codedSpace
variable {M : Hull.{u}} {G : Generic M C.{u}} {h : Closed M} {a : Row.{u}}
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℚ E] {F : Subfield ℝ}

theorem approx_iff {X : Type*} [MetricSpace X] {u v : ℕ → X} {x : X}
    (t : Tendsto u atTop (𝓝 x)) :
    (∀ q : ℚ, 0 < (q : ℝ) → ∃ N, ∀ n ≥ N, dist (u n) (v n) ≤ (q : ℝ)) ↔
      Tendsto v atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop] at t ⊢
  constructor
  · intro k ε he
    obtain ⟨q,hq,l⟩ := exists_rat_btwn (half_pos he)
    obtain ⟨N,b⟩ := k q hq
    obtain ⟨J,c⟩ := t _ (half_pos he)
    refine ⟨max N J,fun n hn => ?_⟩
    have p := (b n (le_of_max_le_left hn)).trans_lt l
    have w := c n (le_of_max_le_right hn)
    rw [dist_comm] at p
    exact (dist_triangle _ (u n) _).trans_lt (by linarith)
  · intro k q hq
    obtain ⟨N,b⟩ := t _ (half_pos hq)
    obtain ⟨J,c⟩ := k _ (half_pos hq)
    refine ⟨max N J,fun n hn => ?_⟩
    have p := b n (le_of_max_le_left hn)
    have w := c n (le_of_max_le_right hn)
    rw [dist_comm] at w
    exact (dist_triangle _ x _).trans (by linarith)

theorem near_iff {π : carrier h →ₗ[ℚ] E} {Q : IU1796.Presentation G Label.{u} E}
    (r : Form h G a π) (q : Presented h a π Q)
    {x y : Series M} {z : Completion E} (t : Tendsto (Q.atLabel ∘ gen h ∘ x) atTop (𝓝 z)) :
    near G a x y ↔ Tendsto (Q.atLabel ∘ y) atTop (𝓝 z) := by
  have test (i j : Trace M Label.{u}) (w : ℚ) :
      G.holds (a (basis i.val - addr j.val) w) ↔
        (w : ℝ) < dist (Q.atLabel (gen h i)) (Q.atLabel j) := by
    rw [IU1796.Presentation.atLabel,IU1796.Presentation.atLabel,dist_eq_norm,
      ← Completion.coe_sub,Completion.norm_coe,q.1,q.1,← map_sub,gen,Equiv.apply_symm_apply]
    exact r.2 (⟨basis i.val,h.one _ i.property⟩ - labels h j) w
  rw [← approx_iff t]
  simp only [near,test,not_lt,Function.comp_apply]

def Receives {D : Type v} [NormedAddCommGroup D] [NormedSpace ℚ D]
    (P : IU1796.Presentation G Label.{u} D) (Q : IU1796.Presentation G Label.{u} E)
    (S : Submodule F (Completion D)) (T : Submodule F (Completion E)) : Prop :=
  ∃ e : S ≃ₗᵢ[F] T, ∃ R : W.{u}, Own M R ∧
    ∀ x : S, ∀ z, Own M z → StreamPoint P x.val z → ∀ w, Own M w →
      (In G (pair z w) R ↔ StreamPoint Q (e x).val w)

theorem named_isometry :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ h : Closed M, ∀ a : Row.{u}, Has M a →
    ∀ (D : Type v) [NormedAddCommGroup D] [NormedSpace ℚ D] (P P' : IU1796.Presentation G Label.{u} D)
      (E : Type u) [NormedAddCommGroup E] [NormedSpace ℚ E] (Q : IU1796.Presentation G Label.{u} E)
      (π : carrier h →ₗ[ℚ] E), Form h G a π → Presented h a π Q →
      Presented h a (total h P) P' → ∀ (F : Subfield ℝ) (S : Submodule F (Completion D))
      (T : Submodule F (Completion E)), Completes P S → Completes Q T → Receives P Q S T := by
  filter_upwards [normalize.{u,v},graph_iff.{u},input_iff.{u,v},input_iff.{u,u},
    list_const (B := C.{u}) Label.{u},stream_iff (B := C.{u}) Label.{u}]
    with M nm gi ip iq lc si G h a ha D _ _ P P' E _ _ Q π fr qq pp F S T s t
  have s' := nm G h D P P' F S pp.1 s
  obtain ⟨e,read⟩ := Diagram.unique_space (reflexive _ _) pp.2 qq.2 s' t
  obtain ⟨hd,_⟩ := s.2.1
  obtain ⟨he,_⟩ := t.2.1
  have eq (i : Trace M Label.{u}) :
      e ⟨P.atLabel i,hd _⟩ = ⟨Q.atLabel (gen h i),he _⟩ := by
    refine (read _ _).mpr ⟨fun _ => gen h i,(si G _).mp (lc G _),?_,tendsto_const_nhds⟩
    have eq' : P'.atLabel (gen h i) = P.atLabel i :=
      congrArg (fun d : D => (d : Completion D)) ((pp.1 _).trans (gen_eq h P i))
    simp only [Function.comp_def,eq']
    exact tendsto_const_nhds
  refine ⟨e,_,(gi G a ha).1,fun x z hz p w hw => ?_⟩
  obtain ⟨r,ir,lim⟩ := (ip G D P _ z).mp p
  have ls : Tendsto (fun n => (⟨P.atLabel (r n),hd _⟩ : S)) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have e₁ := tendsto_iff_dist_tendsto_zero.mp lim
    exact e₁
  have ht : Tendsto (Q.atLabel ∘ gen h ∘ r) atTop (𝓝 (e x).val) := by
    simpa only [Function.comp_def,eq] using
      (continuous_subtype_val.tendsto (e x)).comp ((e.continuous.tendsto x).comp ls)
  rw [(gi G a ha).2 z w hz hw r ir,iq G E Q _ w]
  exact exists_congr fun _ => and_congr_right' (near_iff fr qq ht)

end IU1796.Selector
