import RelayInternalHull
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

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

def Needs (V : ZFCModel.{0}) (J : V.obj → Prop) :=
  ∃ l, ∀ A, Honest V l A → J A

variable {J₁ J₂ : V.obj → Prop}

theorem Needs.both (a : Needs V J₁) (b : Needs V J₂) : Needs V (fun A => J₁ A ∧ J₂ A) := by
  obtain ⟨l,i⟩ := a
  obtain ⟨r,j⟩ := b
  exact ⟨l ++ r,fun A h => ⟨i A (fun p v => h p (List.mem_append.mpr (.inl v))),
    j A (fun p v => h p (List.mem_append.mpr (.inr v)))⟩⟩

theorem Needs.gives (a : Needs V J₁) (h : ∀ A, J₁ A → J₂ A) : Needs V J₂ := by
  obtain ⟨l,i⟩ := a
  exact ⟨l,fun A k => h A (i A k)⟩

def selectsIn (V : ZFCModel.{0}) (J : (Nat → V.obj) → Prop) (A : V.obj) :=
  ∀ s, (∀ j, V.mem (s j) A) → (∃ x, J (push x s)) → ∃ x, V.mem x A ∧ J (push x s)

theorem selection (J : (Nat → V.obj) → Prop) (d : V.D J) : Needs V (selectsIn V J) := by
  obtain ⟨p,k⟩ := d
  refine ⟨[p,ex p],?_⟩
  intro A h s m i
  have a := (h (ex p) (by simp) s m).mpr ((holds_ex _ s p).mpr
    (i.imp fun x u => (k _).mpr u))
  by_contra n
  apply a
  intro x j b
  have y := (h p (by simp) (push x s) (by rintro (_|r); exact j; exact m r)).mp b
  exact n ⟨x,j,(k _).mp y⟩

theorem Needs.take (n : Needs V J₁) (l : List Formula) (m : Count V S) (params : List V.obj) :
    ∃ X A U f, InnerHull V l X A U f ∧ J₁ A ∧ V.sub S A ∧ ∀ x ∈ params, V.mem x A := by
  obtain ⟨r,k⟩ := n
  obtain ⟨X,A,U,f,h,s,p⟩ := internal_hull (l ++ r) m params
  exact ⟨X,A,U,f,⟨h.transitive,h.c,fun φ i => h.honest φ (List.mem_append.mpr (.inl i))⟩,
    k A (fun φ i => h.honest φ (List.mem_append.mpr (.inr i))),s,p⟩

end IU13B2.Dyadic.InternalTree.Loom
