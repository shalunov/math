import WeftSocketRows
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

structure Frame (V : ZFCModel.{0}) (δ X Y A f L K π : V.obj) : Prop where
  slots : V.Product δ V.omega X
  inputs : V.Product (V.succ δ) V.omega Y
  all : sockets V X Y A
  small : Count V A
  keys : V.Map f A V.omega
  inj : V.InjOn f A
  wires : V.Rel A A L (socketWire V δ X Y V.empty V.one V.two)
  bits : V.Rel A V.omega K (socketBit V δ π f V.empty V.one V.two)
  grid : Grid V π

theorem make_frame (c : Count V δ) (d : Grid V π) :
    ∃ X Y A f L K, Frame V δ X Y A f L K π := by
  obtain ⟨X,x⟩ := V.cartesian δ V.omega
  obtain ⟨Y,y⟩ := V.cartesian (V.succ δ) V.omega
  obtain ⟨A,a,b⟩ := socket_set (count_product x c (refl_bound V _))
    (count_product y (succ_small c) (refl_bound V _))
  obtain ⟨f,m,q⟩ := a
  obtain ⟨L,l⟩ := V.relate A A
    (push δ (push X (push Y (push V.empty (push V.one (V.env V.two))))))
    (fun s => socketWire V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1))
    (by unfold socketWire descends; int16410)
  obtain ⟨K,k⟩ := V.relate A V.omega
    (push δ (push π (push f (push V.empty (push V.one (V.env V.two))))))
    (fun s => socketBit V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1))
    (by unfold socketBit Address; int16410)
  exact ⟨X,Y,A,f,L,K,x,y,b,⟨f,m,q⟩,m,q,l,k,d⟩

theorem down_pairs :
    descends V δ (V.ordered α i) (V.ordered γ j) ↔ γ = δ ∨ V.mem γ α := by
  refine ⟨?_,fun q => ⟨_,_,_,_,rfl,rfl,q⟩⟩
  rintro ⟨_,_,_,_,p,q,t⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) p
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) q
  exact t

end IU13B2.Dyadic.InternalTree.Loom
