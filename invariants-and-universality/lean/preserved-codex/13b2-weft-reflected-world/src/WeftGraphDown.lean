import WeftReadOld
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

theorem graph_down (e : Inclusion V E) (d : Grid V π) {L₀ K₀ j : E.obj}
    (w : savedGraph E E.omega (e.j π) (e.j z) E.empty E.one E.two L₀ K₀ j) :
    ∃ L K i, e.j L = L₀ ∧ e.j K = K₀ ∧ e.j i = j ∧
      savedGraph V V.omega π z V.empty V.one V.two L K i := by
  obtain ⟨⟨l,k,m,o⟩,_,_,c⟩ := saved_iff.mp w
  obtain ⟨i,t,rfl⟩ := (digit e _).mp m
  obtain ⟨L,K,a,b⟩ := slot_graphs V π z
  have h := relation_lift e a (old_pair_row e d _ _)
  have y := relation_lift e b (old_pair_row e d _ _)
  have p : e.j V.one = E.one := (e.succ _).trans (congrArg E.succ e.zero)
  have v : e.j V.two = E.two := (e.succ _).trans (congrArg E.succ p)
  rw [e.natural,e.zero] at h
  rw [e.natural,p] at y
  obtain rfl := rel_ext h l
  obtain rfl := rel_ext y k
  have neg : ¬∃ f, Branch V V.omega L f := by
    rintro ⟨f,x⟩
    exact excludes (T := E.omega) (E := e.j L) c.2 (branch_up e x)
  obtain ⟨_,_,r⟩ := (ranking V _ _).mp neg
  refine ⟨L,K,i,rfl,rfl,rfl,saved_iff.mpr ⟨⟨a,b,t,?_⟩,_,_,refl_bound V _,r⟩⟩
  intro n n₀
  have u := o _ ((digit e _).mpr ⟨n,n₀,rfl⟩)
  rw [←v,old_bit] at u
  exact u.trans ⟨e.inj _ _,congrArg e.j⟩

end IU13B2.Dyadic.InternalTree.Loom
