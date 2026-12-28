import WeftEvaluateRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {P₀ Q₁ : V.obj → Prop} {Φ : V.obj → V.obj → Prop}

/-- Every Borel set in the actual internal sigma algebra admits a
countable Boolean circuit with a countable ordinal height bound. -/
theorem circuit_of_borel (b : BorelC V B) :
    ∃ A L K i δ f, V.mem δ V.omegaOne ∧ Circuit V A L δ f ∧ V.mem i A ∧
      ∀ t, V.mem t (C V) → (V.mem t B ↔ Lit V A L K t i) := by
  obtain ⟨N,n⟩ := V.cartesian V.omegaOne (V.power (C V))
  obtain ⟨S,s⟩ := class_exists V N
  obtain ⟨_,A,a,α,p⟩ := (s B).mp (b.2 _ (panel_sigma ⟨n,s⟩))
  obtain ⟨_,_,m,q⟩ := build_plan n a
  obtain ⟨L,K,h⟩ := local_rows m q
  obtain ⟨δ,f,d,w⟩ := circuit_height n a h
  refine ⟨A,L,K,_,δ,f,d,w,p,?_⟩
  intro t r
  obtain ⟨F,v⟩ := evaluation_set V A t
  have z := settle_rows h r v
  refine (v _ _ p).symm.trans ⟨fun j => ⟨A,F,z,p,j⟩,?_⟩
  rintro ⟨_,_,u,k,y⟩
  exact (together w z u p k).mpr y

theorem borel_iff_circuit (b : V.sub B (C V)) : BorelC V B ↔
    ∃ A L K i δ f, V.mem δ V.omegaOne ∧ Circuit V A L δ f ∧ V.mem i A ∧
      ∀ t, V.mem t (C V) → (V.mem t B ↔ Lit V A L K t i) := by
  refine ⟨circuit_of_borel,?_⟩
  rintro ⟨A,L,K,i,_,_,_,w,m,p⟩
  obtain ⟨U,c,e⟩ := borel_circuit w K m
  have l : B = U := V.laws.ext _ _ fun t =>
    ⟨fun z => (e _ (b _ z)).mpr ((p _ (b _ z)).mp z),
      fun z => (p _ (c.1 _ z)).mpr ((e _ (c.1 _ z)).mp z)⟩
  exact l.symm ▸ c

end IU13B2.Dyadic.InternalTree.Loom
