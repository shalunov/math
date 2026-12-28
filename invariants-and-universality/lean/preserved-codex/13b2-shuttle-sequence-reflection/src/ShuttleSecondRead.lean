import ShuttleUpNames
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

def twiceRead (V : ZFCModel.{0}) (α B F H P L Q R δ x : V.obj) :=
  ∃ τ σ, readsBundle V α B P L τ δ ∧ interpret V F τ = bundle V Q R σ δ ∧
    interpret V H σ = x

theorem twice_unique (u : twiceRead V α B F H P L Q R δ x)
    (v : twiceRead V α B F H U A K T γ y) :
    P = U ∧ L = A ∧ Q = K ∧ R = T ∧ δ = γ ∧ x = y := by
  obtain ⟨τ,σ,h,j,rfl⟩ := u
  obtain ⟨τ',σ',h',j',rfl⟩ := v
  obtain ⟨rfl,rfl,rfl,rfl⟩ := bundle_unique h h'
  obtain ⟨r,s⟩ := ordered_inj (M := V) (j.symm.trans j')
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) r
  obtain ⟨rfl,_⟩ := ordered_inj (M := V) s
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem twice_up (u : twiceRead V α B F H P L Q R δ x) (e : Inclusion V E) :
    twiceRead E (e.j α) (e.j B) (e.j F) (e.j H) (e.j P) (e.j L)
      (e.j Q) (e.j R) (e.j δ) (e.j x) := by
  obtain ⟨τ,σ,h,j,rfl⟩ := u
  refine ⟨_,_,bundle_up h e,?_,(interpret_lift e H σ).symm⟩
  rw [← interpret_lift,j]
  simp only [bundle,e.ordered]

end IU13B2.Dyadic.InternalTree.Loom
