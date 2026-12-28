import IU13BClockActual

namespace IU13B1.Supports
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

/-- Bound both the complete first-hull support in the ω₁ cut and
the actual master itself, even if the master is outside the hull. -/
theorem bound (it : Iteration V P L T D) (w : Cut V P V.omegaOne S)
    (h : Rise.Ready V P L A) (c : Count V A) (m : V.mem q S) (s : V.mem t V.omegaOne) :
    ∃ i, V.mem i V.omegaOne ∧ V.mem t i ∧ early V q i ∧
      ∀ p, V.mem p S → V.mem p A → early V p i := by
  obtain ⟨i,j⟩ := (w _).mp m
  obtain ⟨_,_,W,_,cw,l⟩ := ((it.conditions _).mp i).1
  obtain ⟨B,u,r⟩ := Bank13B2.count_union c cw
  obtain ⟨Y,k,v⟩ := Bank13B2.count_union u (Cross.single_count V t)
  obtain ⟨X,eq⟩ := V.cut Y (V.env V.omegaOne) (fun z => V.mem (z 0) (z 1)) (by int16410)
  change ∀ i, V.mem i X ↔ V.mem i Y ∧ V.mem i V.omegaOne at eq
  obtain ⟨b,hb,e⟩ := bounded_cf V.regular_one V.laws.omegaOne_spec.1.1
    (S := X) (fun _ z => ((eq _).mp z).2)
    (ZFCModel.trans (sub_bound (fun _ z => ((eq _).mp z).1)) k)
  refine ⟨b,hb,e _ ((eq _).mpr ⟨(v _).mpr (.inr
    ((V.laws.pair_spec _ _ _).mpr (.inl rfl))),s⟩),?_,?_⟩
  · intro x hx
    exact e _ ((eq _).mpr ⟨(v _).mpr (.inl ((r _).mpr (.inr (l x hx)))),j _ hx⟩)
  intro p hp pa x hx
  obtain ⟨m₀,n⟩ := (w _).mp hp
  exact e _ ((eq _).mpr
    ⟨(v _).mpr (.inl ((r _).mpr (.inl (h.2.2.1 p x m₀ pa hx)))),n _ hx⟩)

end IU13B1.Supports
