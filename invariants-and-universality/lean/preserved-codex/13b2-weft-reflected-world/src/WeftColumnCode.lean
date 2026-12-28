import WeftColumnMake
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
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

theorem code_borel (d : Grid V π) (p : BorelC V B) :
    ∃ z L K i, V.mem z (C V) ∧ savedGraph V V.omega π z V.empty V.one V.two L K i ∧
      ∀ x, V.mem x (C V) → (V.mem x B ↔ Lit V V.omega L K x i) := by
  obtain ⟨L,K,i,R,f,a,m,q⟩ := omega_representation p
  obtain ⟨z,L',K',r,w,u,v⟩ := recorded_deck d m L K
  have b : Circuit V V.omega L' R f :=
    ⟨a.1,a.2.1,fun _ _ x y l => a.2.2 _ _ x y ((u _ _ x y).mp l)⟩
  refine ⟨z,L',K',i,r,saved_iff.mpr ⟨w,_,_,b⟩,?_⟩
  intro x h
  obtain ⟨F,s,_⟩ := solved a K x
  have y : Settled V V.omega L' K' x V.omega F := by
    refine ⟨⟨refl _,fun _ _ _ c _ => c⟩,?_⟩
    intro t j
    apply (s.2 _ j).trans
    exact and_congr (not_congr (exists_congr fun _ => and_congr_right fun g =>
      (v _ _ j ((V.laws.power_spec _ _).mp h _ g)).symm))
      (not_congr (exists_congr fun _ => and_congr_right fun k => and_congr (u _ _ j k).symm Iff.rfl))
  exact (q x h).trans ((settled_iff a s m).symm.trans (settled_iff b y m))

def vertical (V : ZFCModel.{0}) (A : V.obj) :=
  ∀ x, V.mem x (C V) → ∃ B, BorelC V B ∧ ∀ y, V.mem y (C V) → (V.mem y B ↔ V.atPair A x y)

def sectionImage (V : ZFCModel.{0}) (Ω C₀ π a b c A x z : V.obj) :=
  ∃ L K i, savedGraph V Ω π z a b c L K i ∧
    ∀ y, V.mem y C₀ → (V.atPair A x y ↔ Lit V Ω L K y i)

end IU13B2.Dyadic.InternalTree.Loom
