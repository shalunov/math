import AlgebraNames1796

/-! Joint presentation and selector results for §17.9.6.
The ordinary negative implication remains conditional. The generic
statement quantifies over presentations, without assuming that all
internally eligible groups or spaces have already been presented. -/
noncomputable section
namespace IU1796.Selector
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost UniformSpace IU1796.Groups
universe u v
attribute [local instance] realSpace restricted codedSpace
variable {M : Hull.{u}} {G : Generic M C.{u}} {F : Subfield ℝ}

def RealizedFamily (m : Model G K fixedTheta) (sl : Slots M C.{u}) (h : Closed M)
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G) (p : F) (hp : 2 < p) : Prop :=
  ∃ L, SelectedRows h G p.val L ∧
    ∃ H : ∀ i : Trace M Places.{u}, Host h G hf pw p hp (decode (Raw.read L i.val)),
      (∀ i, AlgebraNames m sl hf (H i).P (H i).T) ∧
      ∀ (D : Type v) [NormedAddCommGroup D] [NormedSpace ℚ D]
        (P : IU1796.Presentation G Label.{u} D) (S : Submodule F (Completion D))
        (hn : ∀ x : S, ‖x‖ ∈ F), Completes P S → Law hf pw hn p (pos_of_two hp) →
        ∃ i, Receives P (H i).P S (H i).T

theorem realized :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, Conclusion G K fixedTheta →
      ∀ (m : Model G K fixedTheta) (sl : Slots M C.{u}) (h : Closed M) (F : Subfield ℝ)
        (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G)
        (p : F) (hp : 2 < p), RealizedFamily.{u,v} m sl h hf pw p hp := by
  filter_upwards [host_family.{u,v},algebra_names.{u,u}] with M k a G c m sl h F hf pw p hp
  obtain ⟨L,r,H,w⟩ := k G h c F hf pw p hp
  exact ⟨L,r,H,fun i => a G m sl F hf h _ (r.2.2.1 _ i.property).2.1 _ _ _ _
    (H i).form (H i).desc,w⟩

def CommonField (G : Generic M C.{u}) : Prop :=
  ∃ (m : Model G K fixedTheta) (sl : Slots M C.{u}) (h : Closed M) (F : Subfield ℝ)
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G),
    (∀ w, SingleCut m sl w ↔ ∃ x : F, repr m sl hf x = w) ∧
    (∀ x y : F, x ≤ y ↔ ∀ z, Belongs z (repr m sl hf x) → Belongs z (repr m sl hf y)) ∧
    (∀ w, ArrayCut m sl w → ∃ s, Cells m sl w s ∧
      (RatCauchy s → ∃! x : F, Tendsto s atTop (𝓝 x.val))) ∧
    Suprema G ∧ FieldGraphs m sl hf pw ∧
    StreamExtent.{u,u} G ∧ StreamExtent.{u,u+1} G ∧
    (∀ (D : Type (u+1)) [NormedAddCommGroup D] [NormedSpace ℚ D]
      (P : IU1796.Presentation G Label.{u} D),
      ∃ (S : Submodule F (Completion D)) (hn : ∀ x : S, ‖x‖ ∈ F),
        Completes P S ∧ (∀ (p : F) (hp : 2 < p),
          Law hf pw hn p (pos_of_two hp) ↔ ClarksonHost.Clarkson p.val D) ∧
        ∃ Q : IU1796.Presentation G Label.{u} D, (∀ i, Q.d (gen h i) = P.d i) ∧
          Completes Q S ∧ AlgebraNames m sl hf Q S) ∧
    ∀ (p : F) (hp : 2 < p), RealizedFamily.{u,u} m sl h hf pw p hp ∧
      RealizedFamily.{u,u+1} m sl h hf pw p hp ∧ StreamExclusion.{u,u+1} G F p

theorem same_field :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, Extended G → CommonField G := by
  filter_upwards [closed.{u},field_graphs.{u},stream_extent.{u,u},realized.{u,u},
    realized.{u,u+1},measured.{u,u+1},present.{u,u+1},normalize.{u,u+1},algebra_names.{u,u+1}]
    with M h graphs st small big ms pr nm an G extended
  obtain ⟨m,sl,F,hf,pw,cuts,ord,limits,sup,spaces⟩ := extended.1.2.2.2
  have c := extended.1.2.2.1
  refine ⟨m,sl,h,F,hf,pw,cuts,ord,limits,sup,graphs G m sl F hf pw,st G,
    extended.2.2.2.2.1,?_,fun p hp => ⟨small G c m sl h F hf pw p hp,
      big G c m sl h F hf pw p hp,extended.2.2.2.2.2.2.2 F p hp⟩⟩
  intro D _ _ P
  obtain ⟨S,hn,b,k⟩ := spaces D P
  obtain ⟨a,ha,f⟩ := ms G h D P
  obtain ⟨Q,d⟩ := pr G h a ha D _ f
  exact ⟨S,hn,b,k,Q,fun i => (d.1 _).trans (gen_eq h P i),nm G h D P Q F S d.1 b,
    an G m sl F hf h a ha D _ Q S f d⟩

def JointSelectors (H : FilterOn M Cube.Condition.{u}) : Prop :=
  ∃ (R : Generic M (CohenAlgebra K)) (G : Generic M C),
    Projects (regular _) H R ∧ Projects Cube.cube H G ∧
    Readout.{u,u+1} R ∧ Extended G ∧ CommonField G ∧
    ∀ i : Color K, ∀ n : N, In G (checked _ n) (Cube.real i) ↔
      In R (checked _ n) (Power.bits (κ := ℵ₀) (fun j => IU1637Cohen.bit ℵ₀ (i,j)))

theorem joint_selectors (h : GCH.{u}) :
    ∀ᶠ M in club, (M.Countable → Nonempty (FilterOn M Cube.Condition.{u})) ∧
      ∀ H : FilterOn M Cube.Condition, JointSelectors H := by
  filter_upwards [joint_case h,same_field] with M j f
  refine ⟨j.1,fun H => ?_⟩
  obtain ⟨R,G,a,b,r,e,k⟩ := j.2 H
  exact ⟨R,G,a,b,r,e,f G e,k⟩

/-- Scoped endpoint. No passage from a club of hulls to ZFC consistency,
or from internal powers to ambient face numbers, is made here. -/
theorem selectors_17_9_6 :
    (GCH.{u} → FixedCardinal.Positive K.{u} ∧
      (∀ᶠ M in club, (M.Countable → Nonempty (FilterOn M Cube.Condition.{u})) ∧
        ∀ H : FilterOn M Cube.Condition, JointSelectors H) ∧
      ∀ s : Hull.{u}, s.Countable → ∃ M : Hull.{u}, M.Countable ∧ s ⊆ M ∧
        ∃ H : FilterOn M Cube.Condition, JointSelectors H) ∧
    (K.{u} = 𝔠 → IU179.FaceNumbers K.{u} fixedTheta →
      Negative K.{u} ∧ ExactLists K.{u} ∧ OrdinaryFamilies K.{u}) ∧
    ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ →
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H),
      CompleteSpace H ∧ (∃ S : Set H, _root_.Dense S ∧ #↥S ≤ κ) ∧ ClarksonHost.RealClarkson 2 H ∧
      ∀ (D : Type u) [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D],
        (∃ S : Set D, _root_.Dense S ∧ #↥S ≤ κ) → ClarksonHost.RealClarkson 2 D →
          Nonempty (D →ₗᵢ[ℝ] H) := by
  have prev := interpreted_presentations_17_9_6.{u}
  refine ⟨fun h => ⟨(prev.1 h).1,joint_selectors h,?_⟩,
    fun hc face => ordinary_families hc face theta_lt.le,prev.2.2⟩
  intro s hs
  obtain ⟨M,hc,sub,p⟩ := cofinal (joint_selectors h) hs
  obtain ⟨H⟩ := p.1 hc
  exact ⟨M,hc,sub,H,p.2 H⟩

end IU1796.Selector
