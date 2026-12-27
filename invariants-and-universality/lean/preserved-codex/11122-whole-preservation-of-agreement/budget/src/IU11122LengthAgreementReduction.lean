import IU11122GroundSectionObstruction

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G₀ : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G₀)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen
variable {τ : V.obj}

theorem length_name_readback {Ξ : V.obj}
    (hp : Positive V.toSets b μ p) (tot : FullGraphBelow P p τ)
    (hs : ∀ y, V.mem y S ↔ SignedCut V y) (rc : Rays V S c)
    (law : SignedRayLaw V S c η) (agree : LengthAgreement V S)
    (mz : V.Map z k S) (iz : V.InjOn z k)
    (zs : V.sub Ξ S) (null : UniversallyNullOn V S c Ξ)
    (range : ∀ i, V.mem i k → V.mem (V.app z i) Ξ) :
    ∃ Z, V.sub Z S ∧ ¬ LebesgueLengthNull V Z ∧ NoNullHull V c η Z ∧
      BorelOnOld fair P p τ Z := by
  obtain ⟨Z,sub,pos,read⟩ := agreement_readback fair P hp tot hs rc law.1
    ((length_agreement_iff hs rc law).mp agree) mz iz zs null range
  exact ⟨Z,sub,(signed_length_positive_iff hs rc law sub).mpr pos,pos,read⟩

theorem length_agreement_reduction {Ξ : V.obj} {Y δ f' : (𝓔).obj}
    (hs : ∀ y, V.mem y S ↔ SignedCut V y) (rc : Rays V S c)
    (law : SignedRayLaw V S c η) (agree : LengthAgreement V S)
    (mz : V.Map z k S) (iz : V.InjOn z k)
    (zs : V.sub Ξ S) (null : UniversallyNullOn V S c Ξ)
    (range : ∀ i, V.mem i k → V.mem (V.app z i) Ξ)
    (hy : ∀ y, (𝓔).mem y Y ↔ SignedCut 𝓔 y) (ry : Rays 𝓔 Y δ)
    (mf : (𝓔).Map f' Y Y) :
    ∃ Z g', V.sub Z S ∧ ¬ LebesgueLengthNull V Z ∧ (𝓔).sub (ι Z) Y ∧
      Meas (𝓔).toSets Y δ Y δ g' ∧
      (∀ y, (𝓔).mem y (ι Z) → (𝓔).app g' y = (𝓔).app f' y) ∧
      (GroundSectionObstruction V S c η Z ∨
        ∃ T a m, (𝓔).mem T δ ∧ OpenOnLine 𝓔 Y m ∧ Diff (𝓔).toSets Y m T ∧
          LineContinuousOn 𝓔 Y g' T ∧ (∃ n : N 𝓔, ∀ y, (𝓔).mem y T → SignedBox 𝓔 n y) ∧
          Intersection (𝓔).toSets (ι Z) T a ∧ ¬ LebesgueLengthNull 𝓔 a ∧
          ∀ y, (𝓔).mem y a → (𝓔).app g' y = (𝓔).app f' y) := by
  obtain ⟨τ,p,eq,gp,hp,tot⟩ := full_graph_condition P gen hy mf
  obtain ⟨Z,sub,big,pos,read⟩ :=
    length_name_readback fair P hp tot hs rc law agree mz iz zs null range
  obtain ⟨g',mg,sub',hit⟩ := read gen gp Y δ hy ry
  rw [eq] at hit
  refine ⟨Z,g',sub,big,sub',mg,hit,?_⟩
  by_cases loss : LebesgueLengthNull 𝓔 (ι Z)
  · exact .inl (length_loss_sections fair P gen hs rc law sub pos hy ry gp loss)
  obtain ⟨η',law'⟩ := signed_ray_probability hy ry
  have keep := (signed_length_positive_iff hy ry law' sub').mp loss
  obtain ⟨m,_,w,T,a,_,op,_,mt,dif,cont,box,cap,_,positive⟩ :=
    signed_bounded_lusin hy ry law' mg sub' keep
  exact .inr ⟨T,a,w,mt,op,dif,cont,⟨m+m,box⟩,cap,positive,
    fun _ ma => hit _ ((cap _).mp ma).1⟩

end
end IU11122
