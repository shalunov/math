import InternalNorm1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Norm
open IU1795.Ordinary.Total
open IU1795.Ordinary.Linear
open IU1795.Ordinary.Scalar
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

variable {L : Line V N X} {ops : Operations L} {R₁ : Rules c W N}
    {x₀ y₀ z₀ : Site W →₀ ℝ}
variable {k : ℕ} {r₁ r₂ : ℝ} {D₁ : Coordinates R₁ ops U}
variable {p Γ : S.{u}}

structure Thresholds (V : S.{u}) (N : Clock O) (Γ : S.{u}) : Prop where
  inside : Γ ∈ V
  read : ∀ x, x ∈ Γ ↔ ∃ a b : ℕ, ∃ r : ℚ, (r:ℝ) < dyad a b ∧
    x.Equiv (pairSet (rat N r) (rad N a b))

variable {Pos : Type u} [Preorder Pos]

theorem thresholdsClub (e₀ : Presentation Pos B) (κ θ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ F : FilterOn M Pos, ∀ G : Generic M B, ∀ m : Interpretation G κ θ,
      Link e₀ F m → ∀ V : S.{u}, V.Equiv (extension F) →
        ∀ N : Clock (segment M ℵ₀), (∀ n ∈ segment M ℵ₀, Normalize.sub n (segment M ℵ₀)) →
          ∃ Γ, Thresholds V N Γ := by
  let f := fun i : {q : ℕ × ℕ × ℚ // (q.2.2:ℝ) < dyad q.1 q.2.1} =>
    Tree.pair (ratTree i.val.2.2) (.pair (numer i.val.1) (numer i.val.2.1))
  filter_upwards [batchClub e₀ κ θ f] with M h F G m l V same N down
  obtain ⟨Γ,hΓ,u⟩ := h _ _ _ l _ same
  have e (a b : ℕ) (r : ℚ) :
      (Tree.out.{u} (.pair (ratTree r) (.pair (numer a) (numer b)))).Equiv
        (pairSet (rat N r) (rad N a b)) :=
    pairSet_congr (numeral N down _) (pairSet_congr (numeral N down _) (numeral N down _))
  refine ⟨_,hΓ,fun x => ?_⟩
  rw [u]
  constructor
  · rintro ⟨⟨⟨a,b,r⟩,lt⟩,w⟩
    exact ⟨a,b,r,lt,w.trans (e a b r)⟩
  rintro ⟨a,b,r,lt,w⟩
  exact ⟨⟨(a,b,r),lt⟩,w.trans (e a b r).symm⟩

def Under (O Γ x t : S.{u}) :=
  ∃ r ∈ O, r ∉ x ∧ pairSet r t ∈ Γ

theorem underIff {x₁ : S.{u}} (q : Thresholds V N Γ) (u : Lower N x₁ r₁) (a b : ℕ) :
    Under O Γ x₁ (rad N a b) ↔ r₁ < dyad a b := by
  constructor
  · rintro ⟨x,_,w,h⟩
    obtain ⟨i,j,r,lt,e⟩ := (q.read _).mp h
    obtain ⟨g,v⟩ := groundPair_inj e
    obtain ⟨rfl,rfl⟩ := radEq v
    exact lt_of_le_of_lt (le_of_not_gt (fun t => w ((u.atRat g).mpr t))) lt
  intro h
  obtain ⟨r,v,s⟩ := exists_rat_btwn h
  exact ⟨_,ratIn N r,fun t => v.not_gt ((u.2 _).mp t),
    (q.read _).mpr ⟨_,_,_,s,.refl _⟩⟩

end IU1795.Ordinary.Norm
end
