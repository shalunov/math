import MartinLR.Transfer.Density

/-! Processing a late tree. Only processed calls carry an entry. The
chronological budget gives a bound on identifiers, and a successor, or
a child not occupied by a draw, receives a later identifier. -/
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

namespace Limit

structure Group (M : Model.{u}) where
  plan : Grid.Plan M
  U : Tables M
  R : N M
  Q : N M
  w : N M
  own : Real M → Fn M
  child : Fn M
  r : 0 < R
  q : 0 < Q
  draw : Box plan.trials plan.layout.atoms w
  valid : U.Valid plan.layout plan.H R Q
  prob : ∀ i, i < plan.layout.size → ∀ j, j < U.leaves → ∀ z, z < U.words → U.prob i j z ≤ Q
  step : ∀ x, Inside (own x)

namespace Group
variable (L : Group M)

def full (x : Real M) (i : N M) :=
  sigma L.U.leaves (fun j => L.U.weight i j * L.U.prob i j (Cyl x (L.U.len i j)))

def failed (x : Real M) (i : N M) :=
  L.R*L.Q < (16*L.plan.inverse)*L.own x i

def lost (x : Real M) :=
  16*(L.plan.layout.size*(L.R*L.Q)) <
    L.plan.inverse*sigma L.plan.layout.size (L.full x)

def observed (x : Real M) (j l a : N M) := Good L.plan L.U L.R L.Q L.w x j l a

def clean := ¬ Error L.plan L.U L.R L.Q L.w

theorem fullD (x : Real M) : Inside (L.full x) := by
  let i := Num.norm (V.root M)
  let j := Num.norm (V.last (base M))
  exact graph_exists (sigmaD (F:=fun z j =>
    L.U.weight (asN M z) j * L.U.prob (asN M z) j (Cyl x (L.U.len (asN M z) j)))
    (Num.const _) (timesD (L.U.wD i.up j) (L.U.pD i.up j (cylD (RV.const _) (L.U.lD i.up j)))))

theorem bounded (x : Real M) (i) (hi : i < L.plan.layout.size) : L.full x i ≤ L.R*L.Q := by
  have r : Inside (L.U.weight i) := graph_exists (L.U.wD (Num.const _) (Num.norm (V.root M)))
  apply ll _ (mul_rle (L.valid.wt i hi) _)
  rw [←sum_rmul r]
  exact sigma_mono (L.U.prefix_in x i) (fnProd r (inside_const _))
    (fun j hj => mul_lle _ (L.prob i hi j hj _ (L.valid.room i hi j hj x)))

theorem selected (x : Real M) (g : L.clean)
    (eq : L.U.score x = keep (L.full x) (L.failed x)) (h : L.lost x) :
    (∃ i, i < L.plan.layout.size ∧ L.failed x i ∧
      ¬L.plan.layout.Occupied L.plan.trials L.w i) ∨ ∃ j l a, L.observed x j l a :=
  at_draw L.valid L.r L.q L.draw g (L.fullD x)
    (fun i => (Num.const _).lt (timesD (Num.const _) ((FnV.fixed (L.step x)).call i)))
    (L.bounded x) eq h

end Group

/-- Report fields for the fixed output and stream. The only use of
a late-tree assumption is leaf success and absence of a successor
defect. At limits we require the score identity and the draw check. -/
inductive Call (x : Real M) (active fail : N M → Prop)
    (groups : N M → Group M) (i : N M) : Prop where
  | leaf (s : ¬fail i)
  | successor (k : N M) (later : i < k) (a : active k) (noDefect : ¬(fail i ∧ ¬fail k))
  | limit (id : (groups i).plan.id = i) (clean : (groups i).clean)
      (score : (groups i).U.score x = keep ((groups i).full x) ((groups i).failed x))
      (eq : fail i ↔ (groups i).lost x)
      (child : ∀ k, k < (groups i).plan.layout.size → (groups i).failed x k →
        ¬(groups i).plan.layout.Occupied (groups i).plan.trials (groups i).w k →
        i < (groups i).child k ∧ active ((groups i).child k) ∧ fail ((groups i).child k))

theorem descent {x : Real M} {active fail : N M → Prop} {groups : N M → Group M} {i n : N M}
    (d : LocalPred M active) (v : LocalPred M fail) (upper : ∀ j, active j → j < n)
    (report : ∀ j, active j → Call x active fail groups j) (root : active i) (bad : fail i) :
    ∃ s, i ≤ s ∧ active s ∧ fail s ∧ (groups s).plan.id = s ∧
      ∃ j l a, (groups s).observed x j l a := by
  obtain ⟨s,h,a,b,last⟩ := last_failure d v upper root bad
  cases report s a with
  | leaf q => exact (q b).elim
  | successor k m u e => exact (e ⟨b,last k m u⟩).elim
  | limit id c z eq u =>
    rcases (groups s).selected x c z (eq.mp b) with ⟨k,f,p,g⟩|e
    · obtain ⟨m,y,t⟩ := u k f p g
      exact (last _ m y t).elim
    exact ⟨s,h,a,b,id,e⟩

end Limit
end MartinLR.Transfer

