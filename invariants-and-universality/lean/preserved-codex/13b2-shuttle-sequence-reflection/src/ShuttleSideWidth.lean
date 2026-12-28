import ShuttleLevelDescent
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

theorem side_bound (h : V.Map f X Y) (b : V.AtMost X V.omegaOne)
    (m : side V X F B f Y β n) : V.AtMost n V.omegaOne := by
  obtain ⟨R,r⟩ := V.relate n X (V.env f) (fun s => V.atPair (s 2) (s 1) (s 0)) (by int16410)
  have v (u) (i : V.mem u n) : ∃ x, V.mem x X ∧ V.atPair f x u := by
    obtain ⟨_,x,_,a,_,_,l,_⟩ := (m _).mp i
    exact ⟨x,a,l⟩
  obtain ⟨g,s,t⟩ := select r v
  refine ZFCModel.trans (B := X) ⟨g,s,?_⟩ b
  intro x y l d z
  have q := map_at h (t _ l)
  change V.app f (V.app g x) = x at q
  rw [z] at q
  exact q.symm.trans (map_at h (t _ d))

theorem banks_small (g : Generic (first V) G) (c : CH V) (b : V.Map f (C V) D)
    {n m : (Ext g).obj} (s : signBank g B D f n m) :
    (Ext g).AtMost n (Ext g).omegaOne ∧ (Ext g).AtMost m (Ext g).omegaOne := by
  obtain ⟨r,u,l,_⟩ := c
  let e := checkInclusion (pres V) g
  have h : (Ext g).AtMost (e.j (C V)) (Ext g).omegaOne := by
    rw [←collapse_one g]
    exact lift_bound e ⟨r,u,l⟩
  exact ⟨side_bound (lift_map e b) h s.1,side_bound (lift_map e b) h s.2.1⟩

end IU13B2.Dyadic.InternalTree.Loom
