import TransferBridge1639
import StageCodes1639

/-! §16.3.9. Capture arbitrary W-names for a variety, a carrier and a
multiplication table on checked ordinal rosters. The coefficient arrays
below produce actual names over the smaller algebra. Their images are
equal to the three original names on their common typing condition. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU1631 IU1632 EastonBV EastonBV.Name
namespace IU1639
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]
  {S : Stage κ → Type u} [∀ i, CompleteBooleanAlgebra (S i)]
  {X : Type u}

def roster (X : Type u) : PSet.{u} := .mk X Raw.label

def asSet (a : X → B) : Name B := .sup X (fun x => check (Raw.label x)) a

def coeff (X : Type u) (A : Name B) (x : X) := mem (check (Raw.label x)) A

theorem asSet_read (a : X → B) : coeff X (asSet a) = a :=
  funext (ground_indicator_read Raw.label Raw.label_inj a)

theorem asSet_at {p : B} {A : Name B} (ht : p ≤ sub A (check (roster X))) :
    p ≤ beq A (asSet (coeff X A)) :=
  normalize_check_subset (roster X) ht

abbrev NatKey := ULift.{u} ℕ
abbrev Triple (κ : Cardinal.{u}) := Slot κ × Slot κ × Slot κ

def lawsAt (κ : Cardinal.{u}) (V D M : Name B) : B :=
  modelsTruth (fun n => coeff NatKey V ⟨n⟩) (coeff (Slot κ) D) (coeff (Triple κ) M)

theorem lawsAt_asSet (r : ℕ → B) (d : Slot κ → B) (m : Triple κ → B) :
    lawsAt κ (asSet (fun n : NatKey.{u} => r n.down)) (asSet d) (asSet m) =
    modelsTruth r d m := by
  rw [lawsAt, asSet_read, asSet_read, asSet_read]

/-- Absolute ground tests, in the public W-name coding. -/
theorem lawsAt_ground [Nontrivial B] (E : Equations) {G : Type u} [Group G] (s : G ↪ Slot κ) :
    lawsAt κ (asSet (fun n : NatKey.{u} => bit B (n.down ∈ encode E)))
        (asSet (bit B ∘ (guestCode s).1)) (asSet (bit B ∘ (guestCode s).2)) = ⊤ ↔
      IU.Root.Ch17.JointGroups.Boundary.GroupModels E G := by
  rw [lawsAt, asSet_read, asSet_read, asSet_read]
  exact modelsTruth_ground_top B E s

theorem bounded_names (hk : ℵ₀ ≤ κ) (hc : CCC B)
    (e : ∀ i, CompleteLatticeHom (S i) B)
    (hm : Monotone fun i => Set.range (e i))
    (hd : ∀ z : B, z ≠ ⊥ → ∃ i, ∃ w : S i, e i w ≠ ⊥ ∧ e i w ≤ z)
    (p : B) (V D M : Name B)
    (hv : p ≤ sub V (check (roster NatKey.{u})))
    (hd' : p ≤ sub D (check (roster (Slot κ))))
    (hm' : p ≤ sub M (check (roster (Triple κ)))) :
    ∃ i, ∀ j ≥ i, ∃ (r : NatKey.{u} → S j) (d : Slot κ → S j) (m : Triple κ → S j),
      p ≤ beq V (asSet (e j ∘ r)) ∧ p ≤ beq D (asSet (e j ∘ d)) ∧
      p ≤ beq M (asSet (e j ∘ m)) ∧
      e j (lawsAt κ (asSet r) (asSet d) (asSet m)) = lawsAt κ V D M := by
  obtain ⟨i,hi⟩ := stage_codes hk hc e hm hd (fun n => coeff NatKey V ⟨n⟩)
    (coeff (Slot κ) D) (coeff (Triple κ) M)
  refine ⟨i,fun j hij => ?_⟩
  obtain ⟨r,d,m,hr,hd'',hm'',ht⟩ := hi j hij
  have hV : e j ∘ (fun n : NatKey.{u} => r n.down) = coeff NatKey V :=
    funext fun n => congrFun hr n.down
  refine ⟨fun n => r n.down,d,m,?_,?_,?_,?_⟩
  · rw [hV]; exact asSet_at hv
  · rw [hd'']; exact asSet_at hd'
  · rw [hm'']; exact asSet_at hm'
  · rw [lawsAt_asSet]; exact ht

end IU1639
