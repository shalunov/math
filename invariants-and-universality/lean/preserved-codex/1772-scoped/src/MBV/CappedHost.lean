import MBV.Sheets

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open SparseSpectrum
variable {P : Type u} [Preorder P] {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage r
local notation "I" => Index r

namespace Sheets
variable {m : Levels r} (t : Sheets P m)
local notation "U" => Portals t

def side (a b : U) : B :=
  if m.rank b.1 ≤ m.rank a.1 then t.table (m.rank a.1) a.2.2 b.1 else ⊥

def permits (a b : U) : Prop := m.rank b.1 ≤ max (m.rank a.1) a.2.1

open scoped Classical in
def edge (a b : U) : B :=
  if a.1 ≠ b.1 ∧ t.permits a b ∧ t.permits b a then t.side a b ⊔ t.side b a else ⊥

def host : BooleanSimpleGraph B U where
  bit := t.edge
  symm a b := by
    unfold edge
    split
    · next h => rw [ite_eq_left ⟨Ne.symm h.1,h.2.2,h.2.1⟩,sup_comm]
    · next h => exact (ite_eq_right (fun e => h ⟨Ne.symm e.1,e.2.2,e.2.1⟩)).symm
  loopless a := by simp [edge]

theorem small_star (a : U) : #{b | t.host.bit a b ≠ ⊥} < r := by
  let i := max (m.rank a.1) a.2.1
  let W := Σ x : {x // m.rank x ≤ i}, I × t.code (m.rank x.val)
  let out (w : W) : U := ⟨w.1.val,w.2⟩
  have h : {b | t.host.bit a b ≠ ⊥} ⊆ range out := by
    intro b hb
    change t.edge a b ≠ ⊥ at hb
    have he : t.permits a b := by
      by_contra hn
      exact hb (ite_eq_right (fun h => hn h.2.1))
    exact ⟨⟨⟨b.1,he⟩,b.2⟩,rfl⟩
  exact (mk_le_mk_of_subset h).trans_lt (mk_range_le.trans_lt (t.local_size i))

theorem edge_read (a b : U) {d g : B}
    (same : a.1 = b.1 → d ⊓ g = ⊥)
    (ab : ¬t.permits a b → d ⊓ g = ⊥)
    (ba : ¬t.permits b a → d ⊓ g = ⊥)
    (ha : m.rank b.1 ≤ m.rank a.1 → d ⊓ g = d ⊓ t.table (m.rank a.1) a.2.2 b.1)
    (hb : m.rank a.1 ≤ m.rank b.1 → d ⊓ g = d ⊓ t.table (m.rank b.1) b.2.2 a.1) :
    d ⊓ g = d ⊓ t.host.bit a b := by
  classical
  change d ⊓ g = d ⊓ t.edge a b
  unfold edge
  split
  · rw [inf_sup_left]
    rcases lt_trichotomy (m.rank a.1) (m.rank b.1) with h|h|h
    · rw [side,side,ite_eq_right (not_le.2 h),ite_eq_left h.le,inf_bot_eq,bot_sup_eq,hb h.le]
    · rw [side,side,ite_eq_left h.ge,ite_eq_left h.le,← ha h.ge,← hb h.le,sup_idem]
    · rw [side,side,ite_eq_right (not_le.2 h),ite_eq_left h.le,inf_bot_eq,sup_bot_eq,ha h.le]
  · next h =>
      rw [inf_bot_eq]
      by_cases e : a.1 = b.1
      · exact same e
      by_cases f : t.permits a b
      · exact ba (fun f' => h ⟨e,f,f'⟩)
      exact ab f

#print axioms small_star
#print axioms edge_read
end Sheets
end MixedBV
