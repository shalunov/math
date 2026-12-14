module
public import Steiner.Balls

@[expose] public section

open scoped RealInnerProductSpace
open Set
noncomputable section
namespace Steiner

open scoped Classical

/-- An unordered triple satisfying P, with positive radii and all three contacts. -/
def Trio (P : Ball → Prop) (S : Finset Ball) : Prop :=
  S.card = 3 ∧ (∀ b ∈ S, P b) ∧ ∀ b ∈ S, ∀ d ∈ S, b ≠ d → b.contacts d

def Eligible (P : Ball → Prop) (a b c : Ball) : Prop :=
  P a ∧ P b ∧ P c ∧ a.contacts b ∧ a.contacts c ∧ b.contacts c

variable {a b c d e f : Ball} {P : Ball → Prop} {S : Finset Ball}

lemma contacts_ne (hp : 0 < a.radius) (h : a.contacts b) : a ≠ b := by
  rintro rfl
  unfold Ball.contacts at h
  rw [sub_self, norm_zero] at h
  linarith

lemma trio_intro (hp : ∀ u, P u → 0 < u.radius) (h : Eligible P a b c) :
    Trio P {a,b,c} := by
  rcases h with ⟨ha,hb,hc,hab,hac,hbc⟩
  refine ⟨Finset.card_eq_three.mpr ⟨a,b,c,contacts_ne (hp _ ha) hab,
    contacts_ne (hp _ ha) hac,contacts_ne (hp _ hb) hbc,rfl⟩, ?_, ?_⟩
  · simp [ha,hb,hc]
  intro u hu v hv hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
    first | exact False.elim (hne rfl) | assumption | apply Ball.contacts_swap.mpr; assumption

lemma trio_elim (h : Trio P S) : ∃ a b c, Eligible P a b c ∧ S = {a,b,c} := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp h.1
  have ha : a ∈ ({a,b,c} : Finset Ball) := by simp
  have hb : b ∈ ({a,b,c} : Finset Ball) := by simp
  have hc : c ∈ ({a,b,c} : Finset Ball) := by simp
  exact ⟨a,b,c,⟨h.2.1 _ ha,h.2.1 _ hb,h.2.1 _ hc,h.2.2 _ ha _ hb ab,
    h.2.2 _ ha _ hc ac, h.2.2 _ hb _ hc bc⟩,rfl⟩

lemma Eligible.swap12 (h : Eligible P a b c) : Eligible P b a c := by
  rcases h with ⟨ha,hb,hc,hab,hac,hbc⟩
  exact ⟨hb,ha,hc,Ball.contacts_swap.mp hab,hbc,hac⟩

lemma Eligible.swap23 (h : Eligible P a b c) : Eligible P a c b := by
  rcases h with ⟨ha,hb,hc,hab,hac,hbc⟩
  exact ⟨ha,hc,hb,hac,hab,Ball.contacts_swap.mp hbc⟩

lemma permute_set (h : ({a,b,c} : Finset Ball) = {d,e,f}) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (a=d ∧ b=e ∧ c=f) ∨ (a=d ∧ b=f ∧ c=e) ∨ (a=e ∧ b=d ∧ c=f) ∨
    (a=e ∧ b=f ∧ c=d) ∨ (a=f ∧ b=d ∧ c=e) ∨ (a=f ∧ b=e ∧ c=d) := by
  have ha : a ∈ ({d,e,f} : Finset Ball) := by rw [← h]; simp
  have hb : b ∈ ({d,e,f} : Finset Ball) := by rw [← h]; simp
  have hc : c ∈ ({d,e,f} : Finset Ball) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with h1|h1|h1 <;> rcases hb with h2|h2|h2 <;> rcases hc with h3|h3|h3 <;>
    first | exact (ab (h1.trans h2.symm)).elim | exact (ac (h1.trans h3.symm)).elim
          | exact (bc (h2.trans h3.symm)).elim | tauto

end Steiner
