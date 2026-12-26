import IU1077ShortRelations
import IU1077Energy
import IU1077Boundary
set_option autoImplicit false
open scoped Classical
namespace IU1077.Choices
noncomputable section
open Function Subgroup Cap

variable (c : Choices seedWords)

/-- The selected power relator does not meet the infinite cyclic
direction of the marked element. -/
def missed_power : Prop :=
  ∃ n, ¬ IsOfFinOrder ((c.round n).π (c.element n)) ∧
      ∀ k : ℕ, 0 < k → ((c.round n).π (c.element n))^k ∉
        zpowers ((c.round n).π (c.root n))

def missed_list : Prop :=
  ∃ n, c.force n = none ∧
    ∀ g : (c.H n).map (c.intermediate n).π, ¬ (zpowers g).FiniteIndex

def stage_failure : Prop :=
  ∃ n, Finite (c.tower.Stage n) ∨ ¬icc (c.tower.Stage n) ∨
    ∀ δ, ¬(c.tower.alphabet seedWords n).FourPoint δ

def composite_growth : Prop :=
  ∃ d : ℕ, 1 < d ∧ ∀ k b : ℕ, ∃ n ≥ k, ∃ K : Subgroup (c.tower.Stage (n+1)),
    c.tower.NewComposite n K ∧ b < Nat.card K ∧ d ∣ Nat.card K

/-- Obstruction calculation for any proposed sequence. The disjunction
does not construct successful quotient choices. -/
theorem missing_kazhdan (h : ¬ KazhdanExists)
    (he : Surjective c.element) (hl : Surjective c.list) :
    c.missed_power ∨ c.missed_list ∨ c.stage_failure ∨ c.ShortRelation ∨
      c.composite_growth := by
  by_cases hr : c.missed_power
  · exact Or.inl hr
  right
  by_cases hm : c.missed_list
  · exact Or.inl hm
  right
  by_cases hs : c.stage_failure
  · exact Or.inl hs
  right
  by_cases hprot : c.tower.Protected c.element seedWords.ball
  · right
    have hin : ∀ i, Infinite (c.tower.Stage i) :=
      fun i => ⟨fun hf => hs ⟨i,Or.inl hf⟩⟩
    have hic : ∀ i, icc (c.tower.Stage i) := by
      intro i
      by_contra hi
      exact hs ⟨i,Or.inr (Or.inl hi)⟩
    have hgeom (i : ℕ) : ∃ δ, (c.tower.alphabet seedWords i).FourPoint δ := by
      by_contra! hn
      exact hs ⟨i,Or.inr (Or.inr hn)⟩
    have hlimit := c.tower.limit_infinite c.element hprot hin
    have hi := c.tower.limit_icc c.element hprot hic he
    have hbad : ¬ QuasiFinite c.tower.Limit := fun hq =>
      h ⟨_,_,hlimit,icc_simple hi hq,hq,seed_quotient_property c⟩
    unfold missed_power at hr
    unfold missed_list at hm
    push Not at hr hm
    have ht := c.all_torsion he hr
    have hf := c.fg_proper hl ht hm
    obtain ⟨d,hd,ha⟩ := c.tower.large_births hf hbad
    refine ⟨d,hd,fun k b => ?_⟩
    obtain ⟨δ,hδ⟩ := hgeom k
    exact ha seedWords k δ b hδ
  exact Or.inl (c.explicit_loss hprot)

end
end IU1077.Choices
