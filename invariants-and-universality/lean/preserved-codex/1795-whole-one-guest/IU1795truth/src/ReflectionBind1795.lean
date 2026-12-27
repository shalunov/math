import ReflectionLogic1795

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

namespace Fml

def existsV (f : Term B → Fml B) : Fml B where
  val n ρ := ⨆ i : Name B, (f (.slot n)).val (n+1) (put ρ n i)
  run s n x := ∃ v ∈ s.V, (f (.slot n)).run s (n+1) (put x n v)
  sound n ρ := by
    let p := f (.slot n)
    have h := Truth.some fun i => Truth.atom (p.val (n+1) (put ρ n i))
    unfold Truth at h
    filter_upwards [h,diagonal fun i => p.sound (n+1) (put ρ n i)] with _ j l s x t
    refine (j s.G).trans ?_
    constructor
    · rintro ⟨i,hi,u⟩
      have v := Full.ref s.m hi
      exact ⟨_,s.internal v,(l _ hi s _ (t.extend n v)).mp u⟩
    rintro ⟨a,ha,u⟩
    obtain ⟨i,hx⟩ := s.rep ha
    exact ⟨_,hx.choose,(l _ hx.choose s _ (t.extend n hx)).mpr u⟩

def forallV (f : Term B → Fml B) : Fml B where
  val n ρ := ⨅ i : Name B, (f (.slot n)).val (n+1) (put ρ n i)
  run s n x := ∀ v ∈ s.V, (f (.slot n)).run s (n+1) (put x n v)
  sound n ρ := by
    let p := f (.slot n)
    have h := Truth.all fun i => Truth.atom (p.val (n+1) (put ρ n i))
    unfold Truth at h
    filter_upwards [h,diagonal fun i => p.sound (n+1) (put ρ n i)] with _ j l s x t
    refine (j s.G).trans ?_
    constructor
    · intro u a ha
      obtain ⟨i,hx⟩ := s.rep ha
      exact (l _ hx.choose s _ (t.extend n hx)).mp (u _ hx.choose)
    intro u i hi
    have v := Full.ref s.m hi
    exact (l _ hi s _ (t.extend n v)).mpr (u _ (s.internal v))

def someIn (a : Term B) (f : Term B → Fml B) : Fml B where
  val n ρ := allNameSome (a.name ρ) fun i => (f (.slot n)).val (n+1) (put ρ n i)
  run s n x := ∃ v ∈ a.read s x, (f (.slot n)).run s (n+1) (put x n v)
  sound n ρ := by
    let p := f (.slot n)
    have h := Full.exT (a.name ρ) fun i => Truth.atom (p.val (n+1) (put ρ n i))
    unfold Truth at h
    filter_upwards [h,a.ok ρ,diagonal fun i => p.sound (n+1) (put ρ n i)] with _ j r l s x t
    exact (j s.G).trans (Full.exR s.m (r s x t) fun _ _ hx => l _ hx.choose s _ (t.extend n hx))

def allIn (a : Term B) (f : Term B → Fml B) : Fml B where
  val n ρ := allNameAll (a.name ρ) fun i => (f (.slot n)).val (n+1) (put ρ n i)
  run s n x := ∀ v ∈ a.read s x, (f (.slot n)).run s (n+1) (put x n v)
  sound n ρ := by
    let p := f (.slot n)
    have h := Full.allT (a.name ρ) fun i => Truth.atom (p.val (n+1) (put ρ n i))
    unfold Truth at h
    filter_upwards [h,a.ok ρ,diagonal fun i => p.sound (n+1) (put ρ n i)] with _ j r l s x t
    exact (j s.G).trans (Full.allR s.m (r s x t) fun _ _ hx => l _ hx.choose s _ (t.extend n hx))

end Fml

end IU1795.Forcing
end
