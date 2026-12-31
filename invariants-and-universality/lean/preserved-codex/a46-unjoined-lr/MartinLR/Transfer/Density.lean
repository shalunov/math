import MartinLR.Transfer.Limit
import MartinLR.Grid.Streams

/-! The descent alternative for the sampled layout, at the model's own
size. The event is fixed simultaneously over all candidate streams. -/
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
variable {n t q w j l a R Q : N M} {f : Fn M} {P T : N M → Prop}
  {p : Grid.Plan M} {U : Tables M} {x : Real M}

theorem mul_bridge (a b : N M) : RR.Internal.Rounding.times a b = a*b :=
  RR.Internal.Rounding.times_comm a b

theorem erase_or_child (u : Inside f) (h : LocalPred M P) (g : LocalPred M T)
    (b : ∀ i, i < n → f i ≤ q) (failed : 16*(n*q) < t*sigma n f)
    (occupied : t*sigma n (fun i => Grid.bit (T i)) < 4*n) :
    (∃ i, i < n ∧ P i ∧ ¬T i) ∨ 12*(n*q) < t*sigma n (keep f P) := by
  have z := occupied_indicator (t:=t) u h g b
  simp only [← Counting.mul_eq,mul_bridge] at z
  exact z failed occupied

def Good (p : Grid.Plan M) (U : Tables M) (R Q w : N M) (x : Real M) (j l a : N M) :=
  let L := p.layout
  p.Selected w j l a ∧ ∀ k, k < L.fan →
    L.width l*(R*Q) < p.inverse*block (U.score x) (L.width l) (a*L.fan+k) ∧
    ∃ y, y < L.width l ∧ 0 < U.score x ((a*L.fan+k)*L.width l+y)

def Error (p : Grid.Plan M) (U : Tables M) (R Q : N M) :=
  p.layout.Exception U.book (R*Q) p.inverse p.trials

theorem cost (u : U.Valid p.layout p.H R Q) (r : 0 < R) (q : 0 < Q) :
    LocalPred M (Error p U R Q) ∧
    pow (6*p.s)*totalWords p.layout.atoms p.trials (fun w => Grid.bit (Error p U R Q w)) ≤
      2*volume p.layout.atoms p.trials := by
  obtain ⟨d,b,_⟩ := Tables.all_streams p u r q
  exact ⟨d,b⟩

theorem at_draw (u : U.Valid p.layout p.H R Q) (r : 0 < R) (q : 0 < Q)
    (v : Box p.trials p.layout.atoms w) (g : ¬Error p U R Q w)
    (d : Inside f) (h : LocalPred M P) (b : ∀ i, i < p.layout.size → f i ≤ R*Q)
    (score : U.score x = keep f P)
    (failed : 16*(p.layout.size*(R*Q)) < p.inverse*sigma p.layout.size f) :
    (∃ i, i < p.layout.size ∧ P i ∧ ¬p.layout.Occupied p.trials w i) ∨
      ∃ j l a, Good p U R Q w x j l a := by
  obtain ⟨s,_,z⟩ := (Tables.all_streams p u r q).2.2 w v g
  rcases erase_or_child d h (p.layout.occupiedD p.trials w) b failed s with m|m
  · exact .inl m
  exact .inr (z x (by rwa [score]))

end Limit
end MartinLR.Transfer

