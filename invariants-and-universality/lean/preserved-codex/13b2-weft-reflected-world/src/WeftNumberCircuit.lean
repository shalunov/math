import WeftCaptureClub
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

def numbered (V : ZFCModel.{0}) (A L K g L' K' : V.obj) :=
  V.Map g V.omega A ∧ V.Onto g V.omega A ∧
    V.Rel V.omega V.omega L' (fun i j => V.atPair L (V.app g i) (V.app g j)) ∧
    V.Rel V.omega V.omega K' (fun i j => V.atPair K (V.app g i) j)

theorem number_circuit (c : Count V A) (p : V.mem i A) (L K : V.obj) :
    ∃ g L' K', numbered V A L K g L' K' := by
  obtain ⟨g,m,h⟩ := onto_of_small c ⟨i,p⟩
  obtain ⟨L',y⟩ := V.relate V.omega V.omega (push g (V.env L))
    (fun s => ∃ a b, V.atPair (s 2) (s 0) a ∧ V.atPair (s 2) (s 1) b ∧ V.atPair (s 3) a b)
    (by int16410)
  obtain ⟨K',z⟩ := V.relate V.omega V.omega (push g (V.env K))
    (fun s => ∃ a, V.atPair (s 2) (s 0) a ∧ V.atPair (s 3) a (s 1))
    (by int16410)
  change V.Rel V.omega V.omega L' (fun i j =>
    ∃ a b, V.atPair g i a ∧ V.atPair g j b ∧ V.atPair L a b) at y
  change V.Rel V.omega V.omega K' (fun i j => ∃ a, V.atPair g i a ∧ V.atPair K a j) at z
  refine ⟨g,L',K',m,h,⟨y.1,?_⟩,z.1,?_⟩
  · intro i j b c'
    refine (y.2 _ _ b c').trans ⟨?_,fun v => ⟨_,_,(m.2 _ b).2,(m.2 _ c').2,v⟩⟩
    rintro ⟨_,_,h₀,h₁,t⟩
    rw [map_at m h₀,map_at m h₁]
    exact t
  intro i j b c'
  refine (z.2 _ _ b c').trans ⟨?_,fun v => ⟨_,(m.2 _ b).2,v⟩⟩
  rintro ⟨_,h₀,t⟩
  rw [map_at m h₀]
  exact t

end IU13B2.Dyadic.InternalTree.Loom
