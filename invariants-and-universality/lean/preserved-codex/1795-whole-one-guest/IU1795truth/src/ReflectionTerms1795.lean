import OrdinaryOneGuest1795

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

/-- The local side of the comparison. All constants are read on the same
ordinary carrier. The Boolean side below is independent of this record. -/
structure Scene (M : Hull.{u}) (B : Type u) [CompleteBooleanAlgebra B] where
  G : Generic M B
  κ : Cardinal.{u}
  θ : Cardinal.{u}
  m : Interpretation G κ θ
  V : S.{u}
  same : V.Equiv m.U
  N : Clock (segment M ℵ₀)
  numeral : ∀ n, Full.Ref m (check (numer n).ground) (N.tick n)
  ordinal : ∀ i : Cardinal.{u}, Own M (ord B i) → Full.Ref m (ord B i) (segment M i)

variable (s : Scene M B)

theorem Scene.down {a b : S.{u}} (ha : a ∈ s.V) (hb : b ∈ a) : b ∈ s.V :=
  (PSet.Mem.congr_right s.same).mpr (transitive _ ((PSet.Mem.congr_right s.same).mp ha) hb)

theorem Scene.internal {x : Name B} {a : S.{u}} (hx : Full.Ref s.m x a) : a ∈ s.V :=
  (PSet.Mem.congr_right s.same).mpr (Full.inside s.m hx)

theorem Scene.rep {a : S.{u}} (ha : a ∈ s.V) : ∃ x, Full.Ref s.m x a :=
  Full.represented s.m ((PSet.Mem.congr_right s.same).mp ha)

abbrev Assign (A : Type*) := ℕ → A
def put {A : Type*} (ρ : Assign A) (i : ℕ) (a : A) : Assign A :=
  fun j => if i = j then a else ρ j

def Match (s : Scene M B) (ρ : Assign (Name B)) (x : Assign S.{u}) :=
  ∀ i, Full.Ref s.m (ρ i) (x i)

theorem Match.extend {s : Scene M B} {ρ : Assign (Name B)} {x : Assign S.{u}}
    (t : Match s ρ x) (i : ℕ) {a : Name B} {b : S.{u}} (l : Full.Ref s.m a b) :
    Match s (put ρ i a) (put x i b) := by
  intro j
  unfold put
  split
  · exact l
  exact t j

structure Term (B : Type u) [CompleteBooleanAlgebra B] where
  name : Assign (Name B) → Name B
  read : ∀ {M : Hull.{u}}, Scene M B → Assign S.{u} → S.{u}
  ok : ∀ ρ, ∀ᶠ M in club, ∀ s : Scene M B, ∀ x, Match s ρ x →
    Full.Ref s.m (name ρ) (read s x)

namespace Term

def slot (i : ℕ) : Term B :=
  ⟨fun ρ => ρ i,fun _ x => x i,fun _ => Eventually.of_forall fun _ _ _ h => h i⟩

def tick (i : ℕ) : Term B :=
  ⟨fun _ => check (numer i).ground,fun s _ => s.N.tick i,
    fun _ => Eventually.of_forall fun _ s _ _ => s.numeral i⟩

def initial (i : Cardinal.{u}) : Term B :=
  ⟨fun _ => ord B i,fun {M} _ _ => segment M i,fun _ => (own (ord B i)).mono
    fun _ hi s _ _ => s.ordinal i hi⟩

def pair (a b : Term B) : Term B where
  name ρ := Name.pair (a.name ρ) (b.name ρ)
  read s x := pairSet (a.read s x) (b.read s x)
  ok ρ := ((a.ok ρ).and (b.ok ρ)).mono fun _ h s x t =>
    pairRef (h.1 s x t) (h.2 s x t)

end Term

end IU1795.Forcing
end
