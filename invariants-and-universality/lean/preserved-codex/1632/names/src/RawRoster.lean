import RawChoice

/-! §16.3.2, lines 3206–3209. Extend an enumeration of the host by
the singleton containing the empty set off p. A mixed index denotes
a genuine Boolean name, even if no individual index is decided. -/
noncomputable section
namespace IU1632.Raw
open EastonBV EastonBV.Name
universe u
variable {B : Type u} [CompleteBooleanAlgebra B]

structure Roster (A : Name B) (p : B) (K : Type u) where
  e : K → Name B
  inside : ∀ i, p ≤ mem (e i) A
  cover : ∀ x : Name B, p ⊓ mem x A ≤ ⨆ i, beq x (e i)
  off : ∀ i, pᶜ ≤ beq (e i) empty

namespace Roster
variable {A : Name B} {p : B} {K : Type u}

/-- Restrict each name to p. A one-piece mix has no members off p. -/
def extend (e : K → Name B) (hi : ∀ i, p ≤ mem (e i) A)
    (hc : ∀ x : Name B, p ⊓ mem x A ≤ ⨆ i, beq x (e i)) : Roster A p K := by
  let a : PUnit.{u+1} → B := fun _ => p
  let t (i : K) := mix a (fun _ => e i)
  have hold (i : K) : p ≤ beq (e i) (t i) :=
    (mix_at a (fun _ => e i) (fun j k h => (h (Subsingleton.elim j k)).elim)
      PUnit.unit).trans_eq (beq_symm _ _)
  refine ⟨t, fun i => (le_inf (hold i) (hi i)).trans (mem_congr_item _ _ _), ?_, ?_⟩
  · intro x
    refine (le_inf inf_le_left (hc x)).trans ?_
    rw [inf_iSup_eq]
    exact iSup_le fun i => le_iSup_of_le i
      ((le_inf inf_le_right (inf_le_left.trans (hold i))).trans (beq_trans _ _ _))
  · intro i
    apply ext_le
    · intro w
      unfold t
      rw [mem_mix, inf_iSup_eq]
      exact iSup_le fun _ => (le_inf (inf_le_right.trans inf_le_left) inf_le_left).trans
        (show p ⊓ pᶜ ≤ mem w empty by rw [inf_compl_eq_bot]; exact bot_le)
    · intro w
      rw [mem_empty_read, inf_bot_eq]
      exact bot_le

variable (D : Roster A p K)

def expanded : Name B := namedFamilyValues D.e

theorem mem_expanded (x : Name B) : mem x D.expanded = ⨆ i, beq x (D.e i) := by
  change (⨆ i : K, (⊤ : B) ⊓ beq x (D.e i)) = _
  simp only [top_inf_eq]

theorem expanded_eq : p ≤ beq D.expanded A := by
  apply ext_le
  · intro x
    rw [D.mem_expanded, inf_iSup_eq]
    exact iSup_le fun i => (le_inf (inf_le_right.trans_eq (beq_symm _ _))
      (inf_le_left.trans (D.inside i))).trans (mem_congr_item _ _ _)
  · intro x
    rw [D.mem_expanded]
    exact D.cover x

theorem expanded_nonempty [Nonempty K] : (⨆ x : Name B, mem x D.expanded) = ⊤ := by
  let i := Classical.arbitrary K
  apply top_unique
  apply le_iSup_of_le (D.e i)
  rw [D.mem_expanded]
  exact le_iSup_of_le i (beq_refl _).ge

def realize (x : Index B K) : Name B := mix x.piece D.e

theorem realize_at (x : Index B K) (i : K) : x.piece i ≤ beq (D.realize x) (D.e i) :=
  mix_at x.piece D.e (fun _ _ h => x.apart h) i

theorem agree (x y : Index B K) : x.agree y ≤ beq (D.realize x) (D.realize y) :=
  iSup_le fun i => (inf_le_inf (D.realize_at x i)
    ((D.realize_at y i).trans_eq (beq_symm _ _))).trans (beq_trans _ _ _)

theorem member (x : Index B K) : p ≤ mem (D.realize x) A := by
  calc
    p = ⨆ i, p ⊓ x.piece i := by rw [← inf_iSup_eq, x.total, inf_top_eq]
    _ ≤ _ := iSup_le fun i => (le_inf (inf_le_right.trans
      ((D.realize_at x i).trans_eq (beq_symm _ _))) (inf_le_left.trans (D.inside i))).trans
        (mem_congr_item _ _ _)

theorem represent [Nonempty K] {c : B} (hc : c ≤ p) (x : Name B) (hx : c ≤ mem x A) :
    ∃ i : Index B K, c ≤ beq x (D.realize i) := by
  obtain ⟨i,hi⟩ := Index.select _ ((le_inf hc hx).trans (D.cover x))
  refine ⟨i, ?_⟩
  calc
    c = ⨆ j, c ⊓ i.piece j := by rw [← inf_iSup_eq, i.total, inf_top_eq]
    _ ≤ _ := iSup_le fun j => (le_inf (hi j)
      (inf_le_right.trans ((D.realize_at i j).trans_eq (beq_symm _ _)))).trans
        (beq_trans _ _ _)

end Roster
end IU1632.Raw

#print axioms IU1632.Raw.Roster.extend
#print axioms IU1632.Raw.Roster.expanded_eq
#print axioms IU1632.Raw.Roster.expanded_nonempty
#print axioms IU1632.Raw.Roster.agree
#print axioms IU1632.Raw.Roster.member
#print axioms IU1632.Raw.Roster.represent
