import ReflectionTerms1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Forcing
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary IU1795.Ordinary.Fourth IU1795.Ordinary.Weight
open IU1795.Ordinary.Normalize IU1795.Ordinary.Cauchy IU1795.Ordinary.Scalar
open IU1795.Ordinary.Banach IU1795.Ordinary.Density
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O : S.{u}}

/-- A formula with two interpretations. The actual Boolean value uses the whole
W-type. The reflection lemma ranges over every related assignment, including
different representatives of the same sets. -/
structure Fml (B : Type u) [CompleteBooleanAlgebra B] where
  val : ℕ → Assign (Name B) → B
  run : ∀ {M : Hull.{u}}, Scene M B → ℕ → Assign S.{u} → Prop
  sound : ∀ n ρ, ∀ᶠ M in club, ∀ s : Scene M B, ∀ x, Match s ρ x →
    (s.G.holds (val n ρ) ↔ run s n x)

namespace Fml

def atom (P : Prop) : Fml B where
  val _ _ := by classical exact if P then ⊤ else ⊥
  run _ _ _ := P
  sound _ _ := Eventually.of_forall fun _ s _ _ => by
    by_cases h : P
    · exact ⟨fun _ => h,fun _ => by rw [ite_eq_left h]; exact s.G.top⟩
    rw [ite_eq_right h]
    exact iff_of_false s.G.bot h

def has (a b : Term B) : Fml B where
  val _ ρ := Name.mem (a.name ρ) (b.name ρ)
  run s _ x := a.read s x ∈ b.read s x
  sound _ ρ := ((a.ok ρ).and (b.ok ρ)).mono fun _ u s x t =>
    Full.member s.m (u.1 s x t) (u.2 s x t)

def equal (a b : Term B) : Fml B where
  val _ ρ := beq (a.name ρ) (b.name ρ)
  run s _ x := (a.read s x).Equiv (b.read s x)
  sound _ ρ := ((a.ok ρ).and (b.ok ρ)).mono fun _ u s x t =>
    eqRef (u.1 s x t) (u.2 s x t)

def both (a b : Fml B) : Fml B where
  val n ρ := a.val n ρ ⊓ b.val n ρ
  run s n x := a.run s n x ∧ b.run s n x
  sound n ρ := ((a.sound n ρ).and (b.sound n ρ)).mono fun _ u s x t =>
    s.G.inf.trans (and_congr (u.1 s x t) (u.2 s x t))

def neg (a : Fml B) : Fml B where
  val n ρ := (a.val n ρ)ᶜ
  run s n x := ¬a.run s n x
  sound n ρ := ((a.sound n ρ).and (Truth.atom (a.val n ρ)).neg).mono fun _ u s x t =>
    (u.2 s.G).trans (not_congr (u.1 s x t))

def imp (a b : Fml B) : Fml B where
  val n ρ := a.val n ρ ⇨ b.val n ρ
  run s n x := a.run s n x → b.run s n x
  sound n ρ := by
    have h := (Truth.atom (a.val n ρ)).imp (Truth.atom (b.val n ρ))
    unfold Truth at h
    filter_upwards [a.sound n ρ,b.sound n ρ,h] with _ l r w s x t
    exact (w s.G).trans (imp_congr (l s x t) (r s x t))

def iff (a b : Fml B) : Fml B where
  val := ((a.imp b).both (b.imp a)).val
  run s n x := a.run s n x ↔ b.run s n x
  sound n ρ := (((a.imp b).both (b.imp a)).sound n ρ).mono fun _ h s x t =>
    (h s x t).trans iff_iff_implies_and_implies.symm

def either (a b : Fml B) : Fml B where
  val := (a.neg.imp b).val
  run s n x := a.run s n x ∨ b.run s n x
  sound n ρ := ((a.neg.imp b).sound n ρ).mono fun _ h s x t =>
    (h s x t).trans or_iff_not_imp_left.symm

end Fml

end IU1795.Forcing
end
