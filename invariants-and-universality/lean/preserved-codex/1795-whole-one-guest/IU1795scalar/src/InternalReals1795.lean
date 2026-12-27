import RealOperations1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Scalar
open IU1795.Ordinary.Size
open IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}}

variable {S₀ F₀ R₀ T₀ Z₀ δ₀ : S.{u}}

variable {Pos : Type u} [Preorder Pos]

def CodedLine (V : S.{u}) (N : Clock O) :=
  ∃ X, ∃ L : Line V N X, Nonempty (Operations L)

theorem fieldClub (e₀ : Presentation Pos B) (κ θ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ F : FilterOn M Pos, ∀ G : Generic M B, ∀ m : Interpretation G κ θ,
      Link e₀ F m → ∀ V : S.{u}, V.Equiv (extension F) → Frame V m →
        segment M ℵ₀ ∈ V → (∀ n ∈ segment M ℵ₀, Normalize.sub n (segment M ℵ₀)) →
          ∀ N : Clock (segment M ℵ₀), CodedLine V N := by
  filter_upwards [orderClub e₀ κ θ,boxesClub e₀ κ θ (· + ·),boxesClub e₀ κ θ (· - ·),
    boxesClub e₀ κ θ (· * ·),boxesClub e₀ κ θ (fun x _ => x⁻¹),boxesClub e₀ κ θ powPositive]
    with M o a b d i pw F G m l V same c ho down N
  obtain ⟨Q,q⟩ := o _ _ _ l _ same ho N down
  obtain ⟨X,⟨L⟩⟩ := realLine q c
  obtain ⟨g,hg,fn,r⟩ := ratGraph L c q
  obtain ⟨P,hp,sq⟩ := c.prod L.inside L.inside
  obtain ⟨z,hz,v⟩ := rational L q c 0
  obtain ⟨u,hu,w⟩ := rational L q c 1
  rw [Rat.cast_zero] at v
  rw [Rat.cast_one] at w
  obtain ⟨t,ord⟩ := ordering L c
  obtain ⟨_,add⟩ := a _ _ _ l _ same N down
  obtain ⟨_,sub⟩ := b _ _ _ l _ same N down
  obtain ⟨_,mul⟩ := d _ _ _ l _ same N down
  obtain ⟨_,inv⟩ := i _ _ _ l _ same N down
  obtain ⟨_,pow⟩ := pw _ _ _ l _ same N down
  obtain ⟨A,ha⟩ := binary L c hp sq add (continuous_fst.add continuous_snd)
  obtain ⟨B',hb⟩ := binary L c hp sq sub (continuous_fst.sub continuous_snd)
  obtain ⟨D,hd⟩ := binary L c hp sq mul (continuous_fst.mul continuous_snd)
  obtain ⟨E,he⟩ := binary L c hp sq pow continuousPower
  obtain ⟨I,hI⟩ := invGraph L c inv hd sq hz v hu w
  obtain ⟨J,hJ⟩ := negGraph L c hb sq hz v
  exact ⟨X,L,⟨⟨P,hp,sq,z,hz,v,u,hu,w,t,ord,leastUpper L c,g,hg,fn,r,
    A,ha,B',hb,D,hd,J,hJ,I,hI,E,he⟩⟩⟩

end IU1795.Ordinary.Scalar
end
