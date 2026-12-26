import Rows1639
import Names1639

/-! Local group and embedding tests for arbitrary names on ordinal slots.
All quantifiers in the tests range over checked labels. The input graph,
its domain, the variety and the embedding relation can each be new. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups.Boundary
open EastonBV EastonBV.Name
namespace IU1639.NamedGroup
universe u v w
variable {κ : Cardinal.{u}} {B : Type v} {C : Type w} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]

abbrev Table (κ : Cardinal.{u}) (B : Type v) := (Slot κ → B) × (Triple κ → B)
abbrev Arrow (κ : Cardinal.{u}) (B : Type v) := Slot κ → Slot κ → B

def table {B : Type u} [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) (D M : Name B) : Table κ B :=
  (coeff (Slot κ) D, coeff (Triple κ) M)

def push (e : CompleteLatticeHom B C) (A : Table κ B) : Table κ C :=
  (e ∘ A.1, e ∘ A.2)

def groupTest (A : Table κ B) : B :=
  (⨅ x, ⨅ y, ⨅ z, A.2 (x,y,z) ⇨ (A.1 x ⊓ A.1 y ⊓ A.1 z)) ⊓
  (⨅ x, ⨅ y, (A.1 x ⊓ A.1 y) ⇨ (⨆ z, A.2 (x,y,z))) ⊓
  (⨅ x, ⨅ y, ⨅ z, ⨅ w, (A.2 (x,y,z) ⊓ A.2 (x,y,w)) ⇨ bit B (z = w)) ⊓
  (⨆ e, A.1 e ⊓ (⨅ x, A.1 x ⇨
    (A.2 (e,x,x) ⊓ A.2 (x,e,x) ⊓ (⨆ y, A.2 (y,x,e))))) ⊓
  (⨅ x, ⨅ y, ⨅ z, ⨅ a, ⨅ b, ⨅ c, (A.2 (x,y,a) ⊓ A.2 (y,z,b) ⊓ A.2 (a,z,c)) ⇨ A.2 (x,b,c))

def modelTest (R : ℕ → B) (A : Table κ B) : B :=
  groupTest A ⊓ modelsTruth R A.1 A.2

def arrowTest (A H : Table κ B) (F : Arrow κ B) : B :=
  (⨅ x, ⨅ a, F x a ⇨ (A.1 x ⊓ H.1 a)) ⊓
  (⨅ x, A.1 x ⇨ (⨆ a, F x a)) ⊓
  (⨅ x, ⨅ a, ⨅ b, (F x a ⊓ F x b) ⇨ bit B (a = b)) ⊓
  (⨅ x, ⨅ y, ⨅ a, (F x a ⊓ F y a) ⇨ bit B (x = y)) ⊓
  (⨅ x, ⨅ y, ⨅ z, ⨅ a, ⨅ b, ⨅ c, (A.2 (x,y,z) ⊓ F x a ⊓ F y b ⊓ F z c) ⇨ H.2 (a,b,c))

theorem map_group (e : CompleteLatticeHom B C) (A : Table κ B) :
    e (groupTest A) = groupTest (push e A) := by
  simp only [groupTest, push, Function.comp_apply, map_iInf, map_iSup, map_inf, himp_eq,
    map_sup, map_compl', map_bit]

theorem map_model (e : CompleteLatticeHom B C) (R : ℕ → B) (A : Table κ B) :
    e (modelTest R A) = modelTest (e ∘ R) (push e A) := by
  rw [modelTest, map_inf, map_group, map_modelsTruth]
  rfl

theorem map_arrow (e : CompleteLatticeHom B C) (A H : Table κ B) (F : Arrow κ B) :
    e (arrowTest A H F) = arrowTest (push e A) (push e H) (fun x a => e (F x a)) := by
  simp only [arrowTest, push, Function.comp_apply, map_iInf, map_iSup, map_inf, himp_eq,
    map_sup, map_compl', map_bit]

/-- Host families can be indexed by any roster. A guest can be typed only
on a piece. The choice of both index and map is local to that piece. -/
def Covers (p : B) (κ : Cardinal.{u}) (R : ℕ → B) {J : Type u} (H : J → Table κ B) : Prop :=
  ∀ A : Table κ B, p ⊓ modelTest R A ≤ ⨆ j, ⨆ F, arrowTest A (H j) F

def Family (internal : Bool) (p : B) (κ : Cardinal.{u}) (R : ℕ → B) (q : Cardinal.{u}) : Prop :=
  ∃ (J : Type u) (H : J → Table κ B), #J = q ∧
    (∀ j, p ≤ groupTest (H j)) ∧ (internal = true → ∀ j, p ≤ modelTest R (H j)) ∧
    Covers p κ R H

def number (internal : Bool) (p : B) (κ : Cardinal.{u}) (R : ℕ → B) : Cardinal.{u} :=
  sInf {q | Family internal p κ R q}

variable {B : Type u} [CompleteBooleanAlgebra B]

def readLaws (V : Name B) : ℕ → B := fun n => coeff NatKey V ⟨n⟩

theorem read_table (A : Table κ B) : table κ (asSet A.1) (asSet A.2) = A := by
  rw [table,asSet_read,asSet_read]

theorem read_laws (R : ℕ → B) :
    readLaws (asSet (fun n : NatKey.{u} => R n.down)) = R := by
  unfold readLaws
  rw [asSet_read]

theorem covers_names {p : B} {V : Name B} {J : Type u} {H : J → Table κ B} :
    Covers p κ (readLaws V) H ↔
      ∀ D M : Name B, p ⊓ (groupTest (table κ D M) ⊓ lawsAt κ V D M) ≤
       ⨆ j, ⨆ Z : Name B, arrowTest (table κ D M) (H j)
        (fun x a => coeff (Slot κ × Slot κ) Z (x,a)) := by
  constructor
  · intro h D M
    refine (h (table κ D M)).trans (iSup_mono fun j => iSup_le fun F => ?_)
    refine le_iSup_of_le (asSet (fun z : Slot κ × Slot κ => F z.1 z.2)) ?_
    rw [asSet_read]
  · intro h A
    have ha := h (asSet A.1) (asSet A.2)
    rw [read_table,lawsAt,asSet_read,asSet_read] at ha
    exact ha.trans (iSup_mono fun j => iSup_le fun Z => le_iSup _ _)

end IU1639.NamedGroup
