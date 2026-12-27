import ForcingReflection1795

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

variable {s : Scene M B} {n : ℕ} {x : Assign S.{u}}
  {t w : Term B} {a b : S.{u}} {f g : Fml B} {p q : Prop}

def Read (s : Scene M B) (n : ℕ) (x : Assign S.{u}) (t : Term B) (a : S.{u}) :=
  ∀ y, (∀ i, i < n → y i = x i) → t.read s y = a

theorem Read.get (h : Read s n x t a) : t.read s x = a := h _ fun _ _ => rfl

theorem Read.wk {c : S.{u}} (h : Read s n x t a) : Read s (n+1) (put x n c) t a := by
  intro y hy
  apply h
  intro i hi
  rw [hy i (by omega),put,ite_eq_right (by omega)]

theorem Read.here : Read s (n+1) (put x n a) (.slot n) a := by
  intro y hy
  change y n = a
  rw [hy n (by omega),put,ite_eq_left rfl]

theorem Read.tick (i : ℕ) : Read s n x (.tick i) (s.N.tick i) := fun _ _ => rfl

theorem Read.initial (i : Cardinal.{u}) : Read s n x (.initial i) (segment M i) :=
  fun _ _ => rfl

theorem Read.pair (h : Read s n x t a) (k : Read s n x w b) :
    Read s n x (.pair t w) (pairSet a b) := by
  intro y hy
  change pairSet _ _ = _
  rw [h y hy,k y hy]

def Runs (s : Scene M B) (n : ℕ) (x : Assign S.{u}) (f : Fml B) (p : Prop) :=
  f.run s n x ↔ p

namespace Runs
theorem atom (p : Prop) : Runs s n x (.atom p) p := Iff.rfl

theorem has (h : Read s n x t a) (k : Read s n x w b) : Runs s n x (.has t w) (a ∈ b) := by
  change (t.read s x ∈ w.read s x) ↔ _
  rw [h.get,k.get]

theorem equal (h : Read s n x t a) (k : Read s n x w b) :
    Runs s n x (.equal t w) (a.Equiv b) := by
  change (t.read s x).Equiv (w.read s x) ↔ _
  rw [h.get,k.get]

theorem both (h : Runs s n x f p) (k : Runs s n x g q) : Runs s n x (.both f g) (p ∧ q) :=
  and_congr h k
theorem either (h : Runs s n x f p) (k : Runs s n x g q) : Runs s n x (.either f g) (p ∨ q) :=
  or_congr h k
theorem imp (h : Runs s n x f p) (k : Runs s n x g q) : Runs s n x (.imp f g) (p → q) :=
  imp_congr h k
theorem iff (h : Runs s n x f p) (k : Runs s n x g q) : Runs s n x (.iff f g) (p ↔ q) :=
  iff_congr h k
theorem neg (h : Runs s n x f p) : Runs s n x (.neg f) (¬p) := not_congr h

variable {F : Term B → Fml B} {P : S.{u} → Prop}

theorem allIn (h : Read s n x t a)
    (k : ∀ v, Runs s (n+1) (put x n v) (F (.slot n)) (P v)) :
    Runs s n x (.allIn t F) (∀ v ∈ a, P v) := by
  change (∀ v ∈ t.read s x, (F _).run _ _ _) ↔ _
  rw [h.get]
  exact forall_congr' fun v => imp_congr_right fun _ => k v

theorem someIn (h : Read s n x t a)
    (k : ∀ v, Runs s (n+1) (put x n v) (F (.slot n)) (P v)) :
    Runs s n x (.someIn t F) (∃ v ∈ a, P v) := by
  change (∃ v ∈ t.read s x, (F _).run _ _ _) ↔ _
  rw [h.get]
  exact exists_congr fun v => and_congr_right fun _ => k v

theorem forallV (k : ∀ v, Runs s (n+1) (put x n v) (F (.slot n)) (P v)) :
    Runs s n x (.forallV F) (∀ v ∈ s.V, P v) :=
  forall_congr' fun v => imp_congr_right fun _ => k v

theorem existsV (k : ∀ v, Runs s (n+1) (put x n v) (F (.slot n)) (P v)) :
    Runs s n x (.existsV F) (∃ v ∈ s.V, P v) :=
  exists_congr fun v => and_congr_right fun _ => k v

variable {ι : Type} [Countable ι] {F' : ι → Fml B} {P' : ι → Prop}

theorem allIndex (h : ∀ i, Runs s n x (F' i) (P' i)) :
    Runs s n x (.allIndex F') (∀ i, P' i) := forall_congr' h
theorem someIndex (h : ∀ i, Runs s n x (F' i) (P' i)) :
    Runs s n x (.someIndex F') (∃ i, P' i) := exists_congr h

end Runs

end IU1795.Forcing
end
