import OrdinalBanach1796

noncomputable section
namespace IU1796.WordHost
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension UniformSpace
open FixedCardinal FixedCardinal.SectionHost IU1796.Selector
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}}

open IU1794 IU1796.Groups
attribute [local instance] realSpace restricted codedSpace

def SameField (G : Generic M C.{u}) :=
  ∃ (m : Model G K fixedTheta) (sl : Slots M C.{u}) (h : Selector.Closed M)
    (k : ClosedWords M) (F : Subfield ℝ) (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x)
    (pw : PowClosed G),
    (∀ w, SingleCut m sl w ↔ ∃ x : F, repr m sl hf x = w) ∧
    (∀ x y : F, x ≤ y ↔ ∀ z, Belongs z (repr m sl hf x) → Belongs z (repr m sl hf y)) ∧
    (∀ w, ArrayCut m sl w → ∃ s, Cells m sl w s ∧
      (RatCauchy s → ∃! x : F, Tendsto s atTop (𝓝 x.val))) ∧
    Suprema G ∧ FieldGraphs m sl hf pw ∧
    ∀ (p : F) (hp : 2 < p),
      RealizedFamily.{u,u} m sl h hf pw p hp ∧
      RealizedFamily.{u,u+1} m sl h hf pw p hp ∧
      StreamExclusion.{u,u+1} G F p ∧ Avoidance m sl h k hf pw p hp ∧
      ShortNames G m sl h k hf pw p hp ∧ ExactDiagrams m sl h hf pw p hp ∧
      OrdinalBanach m sl h hf pw p hp

theorem combine (gch : GCH.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, AllKeys G → CommonField G → SameField G := by
  filter_upwards [closed_words,avoidance gch,short_names gch,diagram_upper.{u,u},
    diagram_upper.{u,u+1},diagram_lower.{u,u},diagram_lower.{u,u+1}]
    with M k a s us ub ls lb G keys cm
  obtain ⟨m,sl,h,F,hf,pw,cuts,ord,lim,sup,graphs,_,_,_,e⟩ := cm
  refine ⟨m,sl,h,k,F,hf,pw,cuts,ord,lim,sup,graphs,fun p hp => ?_⟩
  obtain ⟨r,t,x⟩ := e p hp
  have sn := s G m sl h k F hf pw p hp
  have eq : ExactDiagrams m sl h hf pw p hp :=
    ⟨us G m sl h F hf pw p hp r,ub G m sl h F hf pw p hp t,
      ls G m sl h k F hf pw p hp sn,lb G m sl h k F hf pw p hp sn⟩
  exact ⟨r,t,x,a G m sl h k F hf pw p hp,sn,eq,ordinal_banach keys eq⟩

def JointLists (H : FilterOn M Cube.Condition.{u}) : Prop :=
  ∃ (R : Generic M (CohenAlgebra K)) (G : Generic M C),
    Projects (regular _) H R ∧ Projects Cube.cube H G ∧
    Readout.{u,u+1} R ∧ Extended G ∧ CommonField G ∧ AllGroups G ∧ SameField G ∧
    ∀ i : Color K, ∀ n : N, In G (checked _ n) (Cube.real i) ↔
      In R (checked _ n) (Power.bits (κ := ℵ₀) (fun j => IU1637Cohen.bit ℵ₀ (i,j)))

theorem joint_lists (h : GCH.{u}) :
    ∀ᶠ M in club, (M.Countable → Nonempty (FilterOn M Cube.Condition.{u})) ∧
      ∀ H : FilterOn M Cube.Condition, JointLists H := by
  filter_upwards [(selectors_17_9_6.1 h).2.1,all_keys,combine h] with M a k c
  refine ⟨a.1,fun H => ?_⟩
  obtain ⟨R,G,u,v,r,x,b,d⟩ := a.2 H
  exact ⟨R,G,u,v,r,x,b,all_groups (k G) x,c G (k G) b,d⟩

/-- Presentation results for §17.9.6, including ordinal lists. This theorem
does not assert relative consistency or identify arbitrary internal spaces
and groups with the represented objects. -/
theorem embeddings_17_9_6 :
    (GCH.{u} → FixedCardinal.Positive K.{u} ∧
      (∀ᶠ M in club, (M.Countable → Nonempty (FilterOn M Cube.Condition.{u})) ∧
        ∀ H : FilterOn M Cube.Condition, JointLists H) ∧
      ∀ s : Hull.{u}, s.Countable → ∃ M : Hull.{u}, M.Countable ∧ s ⊆ M ∧
        ∃ H : FilterOn M Cube.Condition, JointLists H) ∧
    (K.{u} = 𝔠 → IU179.FaceNumbers K.{u} fixedTheta →
      Negative K.{u} ∧ ExactLists K.{u} ∧ OrdinaryFamilies K.{u}) ∧
    ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ →
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H),
      CompleteSpace H ∧ (∃ S : Set H, _root_.Dense S ∧ #↥S ≤ κ) ∧ ClarksonHost.RealClarkson 2 H ∧
      ∀ (D : Type u) [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D],
        (∃ S : Set D, _root_.Dense S ∧ #↥S ≤ κ) → ClarksonHost.RealClarkson 2 D →
          Nonempty (D →ₗᵢ[ℝ] H) := by
  have prev := selectors_17_9_6.{u}
  refine ⟨fun h => ⟨(prev.1 h).1,joint_lists h,?_⟩,prev.2⟩
  intro s hs
  obtain ⟨M,hc,sub,p⟩ := cofinal (joint_lists h) hs
  obtain ⟨H⟩ := p.1 hc
  exact ⟨M,hc,sub,H,p.2 H⟩

end IU1796.WordHost
