import MartinLR.Transfer.Filtered

/-! G takes a padded candidate (zero denotes blank) and enforces the
score threshold, then chooses copy or a balanced event by first crossing. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Grid

open Schedule
namespace Filtered
variable {m n t j r ξ β : N M} {a g : Fn M} {s : N M → Fn M}
  {x K : Real M} {V : N M → N M → Real M → N M}

def rule (t n : N M) (g : Fn M) (s : N M → Fn M) (r : N M) :=
  if 16*t*n < s (g r) r then g r else 0

theorem ruleD (t n) (gD : Inside g) (d : Block.Table s) : Inside (rule t n g s) := by
  let r := Num.norm (IU823FO.V.root M)
  let w := (FnV.fixed gD).call r
  exact graph_exists (Num.cond ((Num.const _).lt (d w r)) w (Num.const _))

theorem rule_iff : rule t n g s r = S j ↔ g r = S j ∧ 16*t*n < s (S j) r := by
  unfold rule
  split
  · rename_i b
    exact ⟨fun e => ⟨e,e ▸ b⟩,And.left⟩
  rename_i b
  exact iff_of_false (ne_of_lt (ltS.mpr (zle _)))
    (fun h => b (by rw [h.1]; exact h.2))

theorem split_rule (u : Inside g) (hm : 0 < m)
    (atoms : ∀ j, 16*tally (fun r => g r = S j) m ≤ m) :
    m < 2*tally (fun r => g r = 0) m ∨
      ∃ k, m ≤ 4*Block.weight g m k ∧ 2*Block.weight g m k ≤ m := by
  by_cases h : m ≤ 2*tally (Block.ordinary g) m
  · right
    have z := Block.crossing u hm
    simp only [←Counting.mul_eq,Limit.mul_bridge] at z
    exact z atoms h
  have e : m ≤ tally (Block.ordinary g) m + tally (fun r => g r = 0) m := by
    apply tally_cover (Block.ordinaryD u) (fun r => ((FnV.fixed u).call r).eq (Num.const _))
    intro i _
    rcases zle (g i) with b|b
    · exact .inr b.symm
    exact .inl b
  left
  have l := (total _ _).resolve_left h
  have two (i : N M) : 2*i = i+i := by grind
  rw [two] at l ⊢
  grind

/-- When the score rows are those of (1), no matter how the ordinary
candidate was obtained, the rule either copies and has a strict majority
of blanks, or has an actual threshold event in [1/4,1/2]. -/
theorem decision (c : Coins m) (k : Hyp.Full K) (b : Inside a)
    (v : ∀ j, Scalar (V j)) (l : ∀ j i, i < n → Window c.width (V j i))
    (below : ∀ i, i < n → Cut.below K β (a i))
    (prior : ∀ i, i < n → ξ = a i ∨ Hyp.Lt K ξ (a i))
    (ht : 0 < t) (hn : 0 < n) (u : Inside g) (d : Block.Table s)
    (e : ∀ j r, r < m → s (S j) r =
      sigma n (fun i => sample c K β ξ a t (V j) x i r)) :
    let G := rule t n g s
    m < 2*tally (fun r => G r = 0) m ∨
      ∃ k, m ≤ 4*Block.weight G m k ∧ 2*Block.weight G m k ≤ m := by
  have z := ruleD t n u d
  apply split_rule z (by rw [(c.full.card (look_in _)).eq (level_count _)]; exact pow_pos _)
  intro j
  apply atom c k b (v j) (l j) below prior ht hn z x
  intro r hr w
  rw [←e _ _ hr]
  exact (rule_iff.mp w).2

end Filtered
end MartinLR.Transfer

