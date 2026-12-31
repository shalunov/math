import MartinLR.Grid.Reservation

/-! The fresh row mask at the first child of q. An address reserved
on entry or already covered by an earlier copy cannot be in this block.
The argument uses the actual ordinal cut, including the top cut. -/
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
namespace Fresh
variable {K : Real M} {β γ ρ i j m n : N M} {f g : Fn M}

def listed (f : Fn M) (n i : N M) := ∃ j, j < n ∧ f j = i
def blockRow (K : Real M) (β γ : N M) (g : Fn M) (m i : N M) :=
  listed g m i ∧ Cut.below K β i ∧ ¬Cut.below K γ i

theorem listedD (u : Inside g) (m) : LocalPred M (listed g m) := by
  intro Γ A I i
  let a := Num.norm (V.last A)
  exact D.exN ((a.lt (Num.const _)).and (((FnV.fixed u).call a).eq i.up))

theorem rowD (K : Real M) (β γ) (u : Inside g) (m) : LocalPred M (blockRow K β γ g m) :=
  fun i => (listedD u m i).and ((Cut.belowD (RV.const _) (Num.const _) i).and
    (Cut.belowD (RV.const _) (Num.const _) i).neg)

theorem prior (h : Hyp.Full K) (p : Cut.Pick K β f n ρ) (q : Cut.Last K γ ρ)
    (v : i = 0 ∨ listed f n i) (b : Cut.below K β i) : Cut.below K γ i := by
  apply Cut.down h _ q.1
  rcases v with rfl|⟨j,l,rfl⟩
  · exact p.1.2.1
  exact p.1.2.2 j l b

theorem fresh (h : Hyp.Full K) (p : Cut.Pick K β f n ρ) (q : Cut.Last K γ ρ)
    (r : blockRow K β γ g m i) :
    i ≠ 0 ∧ ¬listed f n i ∧ ¬Cut.below K γ i := by
  have z := fun t => r.2.2 (prior h p q t r.2.1)
  exact ⟨fun t => z (.inl t),fun t => z (.inr t),r.2.2⟩

/-- Cut γ follows ρ. Every copy before a changed row in this trial is
at a strictly earlier row, even if it is after the start of the interval. -/
theorem order (h : Hyp.Full K) (r : blockRow K β γ g m i)
    (a : Cut.below K γ j) : Hyp.Lt K j i := by
  rcases Cut.linear h j i with e|e|e
  · exact (r.2.2 (e ▸ a)).elim
  · exact e
  exact (r.2.2 (Cut.down h e a)).elim

theorem covered (a : listed g m i) (b : Cut.below K β i) :
    Cut.below K γ i ∨ blockRow K β γ g m i :=
  or_iff_not_imp_left.mpr fun e => ⟨a,b,e⟩

/-- Across successive trials, the support through the preceding
endpoint is reserved before the first child at the next trial. -/
theorem separated {g' : Fn M} {m' γ' : N M}
    (h : Hyp.Full K) (p : Cut.Pick K β f n ρ) (q : Cut.Last K γ' ρ)
    (reserve : ∀ j, j < m → Cut.below K β (g j) → listed f n (g j))
    (s : blockRow K β γ g m i) (t : blockRow K β γ' g' m' j) :
    Hyp.Lt K i j := by
  obtain ⟨⟨l,b,rfl⟩,z,_⟩ := s
  exact order h t (prior h p q (.inr (reserve l b z)) z)

end Fresh
end MartinLR.Transfer

