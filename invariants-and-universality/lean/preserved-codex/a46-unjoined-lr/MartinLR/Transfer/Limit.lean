import MartinLR.Transfer.Block

/-! The limit alternatives. All scores have the same integer denominator
q. In the schedule t is 16/e, f is the score at the parent cut on each
child, and keep f P erases scores of children that fail at their own cut. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open Counting
namespace Limit
variable {P R : N M → Prop} {m n i j t q : N M} {g f : Fn M}

def keep (f : Fn M) (P : N M → Prop) (i : N M) := if P i then 0 else f i
theorem keep_in (u : Inside f) (h : LocalPred M P) : Inside (keep f P) :=
  graph_exists (Num.cond (h (Num.norm (V.root M))) (Num.const _)
    ((FnV.fixed u).call (Num.norm (V.root M))))

theorem erase (u : Inside f) (h : LocalPred M P) (b : ∀ i, i < n → f i ≤ q) :
    accum f n ≤ accum (keep f P) n + q*tally P n := by
  let k := fun i => if P i then (1:N M) else 0
  have d : Inside k := graph_exists (Num.cond (h (Num.norm (V.root M))) (Num.const _) (Num.const _))
  have e : accum k n = tally P n := RR.Internal.Listing.Lottery.Shift.Energy.tally_eq _ _
  have m : Inside (fun i => q*k i) := graph_exists
    (timesD (Num.const _) ((FnV.fixed d).call (Num.norm (V.root M))))
  rw [← e,←mul_eq,←RR.Internal.Energy.sum_scale d]
  simp only [mul_eq]
  rw [← Block.plus_sum (keep_in u h) m]
  apply sum_sub u (RR.Internal.Listing.Lottery.inside_add (keep_in u h) m)
  intro i l
  by_cases a : P i
  · simp only [keep,k,ite_eq_left a,zp,←mul_eq,times_comm q,unit_times]
    exact b i l
  simp only [keep,k,ite_eq_right a,←mul_eq,times_zero,p0]
  exact refl _

theorem alternative (u : Inside f) (h : LocalPred M P) (r : LocalPred M R)
    (b : ∀ i, i < n → f i ≤ q) (failed : 16*(n*q) < t*accum f n)
    (occupied : t*tally R n < 4*n) :
    (∃ i, i < n ∧ P i ∧ ¬R i) ∨ 12*(n*q) < t*accum (keep f P) n := by
  by_cases p : ∃ i, i < n ∧ P i ∧ ¬R i
  · exact .inl p
  have sub : tally P n ≤ tally R n := (tally_card h _).subset (tally_card r _)
    (fun i v => ⟨not_not.mp (fun a => p ⟨i,v.2,v.1,a⟩),v.2⟩)
  have z := monotone q (ll (monotone t sub) (le_of_lt occupied))
  have w := tll failed (monotone t (erase u h b))
  rw [show q*(4*n)=4*(n*q) by grind,show q*(t*tally P n)=t*(q*tally P n) by grind] at z
  rw [show 16*(n*q)=12*(n*q)+4*(n*q) by grind,
    show t*(accum (keep f P) n+q*tally P n)=
      t*accum (keep f P) n+t*(q*tally P n) by grind] at w
  right
  exact (total _ _).resolve_left (fun l => nlt (sum_mono l z) w)

/-- A clopen group chosen with the manuscript occupancy estimate.
Only the sparse, erased scores can trigger an interval on the right. -/
theorem occupied_indicator (u : Inside f) (h : LocalPred M P) (r : LocalPred M R)
    (b : ∀ i, i < n → f i ≤ q) (failed : 16*(n*q) < t*accum f n)
    (occupied : t * accum (fun i => if R i then 1 else 0) n < 4*n) :
    (∃ i, i < n ∧ P i ∧ ¬R i) ∨ 12*(n*q) < t*accum (keep f P) n := by
  apply alternative u h r b failed
  rwa [← RR.Internal.Listing.Lottery.Shift.Energy.tally_eq R n]

/-- Finite descent in chronological entry order. Maximize the identifier
of an unoccupied failing node inside the current report. -/
theorem last_failure {active fail : N M → Prop} (d : LocalPred M active)
    (v : LocalPred M fail) (upper : ∀ i, active i → i < n)
    (root : active i) (bad : fail i) :
    ∃ j, i ≤ j ∧ active j ∧ fail j ∧ ∀ k, j < k → active k → ¬fail k := by
  let S := fun j => active j ∧ fail j
  have a : LocalPred M S := fun j => (d j).and (v j)
  have u : Bounded S := ⟨n,fun _ b => upper _ b.1⟩
  obtain ⟨j,h,g⟩ := maximum (p:=S) (f:=fun x => x) a u (graph_exists (Num.norm (V.root M))) ⟨i,root,bad⟩
  have z (k) (p : S k) : k ≤ j := g k p
  exact ⟨j,z i ⟨root,bad⟩,h.1,h.2,fun k l a b => nlt (z k ⟨a,b⟩) l⟩

end Limit
end MartinLR.Transfer

