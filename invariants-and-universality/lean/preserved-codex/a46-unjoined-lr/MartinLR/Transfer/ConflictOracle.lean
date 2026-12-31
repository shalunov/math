import MartinLR.Transfer.NameOracle
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 410000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

variable {K' L' R' F' G' W' P' H' T'' : Fn M}

variable (y : C.o=IU823FO.bit Y) (key : Computes C.o (IU823FO.bit C.K))

namespace Allocation
open Chunks
variable {p s b₀ : N M} {I U' V' : Γ → N M} {R' : Γ → Real M}

theorem equalPrefix (u : Computes o a) (v : Computes o b) (w : Computes o f) :
    Check o (fun z => Agree (sample (a z)) (sample (b z)) (f z)) := by
  apply (Check.eq (sampleCyl u w) (sampleCyl v w)).congr
  intro z
  constructor
  · intro h
    apply agreeCyl
    rw [h]
    exact IU821FO.own _ _
  exact cyl_eq

structure Record (o : Fn M) (H : N M → Fn M) (V : N M → N M → Fn M) : Prop where
  len : ∀ {f g : Fn M}, Computes o f → Computes o g → Computes o (fun z => H (f z) (g z))
  words : ∀ {f g a : Fn M}, Computes o f → Computes o g → Computes o a →
    Computes o (fun z => V (f z) (g z) (a z))

namespace Record
variable {H : N M → Fn M} {V : N M → N M → Fn M}

theorem offends (u : Record o H V) (x : Computes o f) (y : Computes o a)
    (r : Computes o b) (j : Computes o g) (i : Computes o K') (w : Computes o L') :
    Check o (fun z => Spacing.Offends (H (f z)) (sample (a z)) (sample (b z))
      (g z) (K' z) (L' z)) := by
  let A := fun z => pow (lo (L' z))
  let Q := fun z p k => p+(A z+A z+A z)=K' z ∧ k+A z=K' z ∧
    Agree (sample (a z)) (sample (b z)) (H (f z) p) ∧
    ¬Agree (sample (a z)) (sample (b z)) (H (f z) k)
  have v : Check o (fun z => ∃ p, p<S (K' z) ∧ ∃ k, k<S (K' z) ∧ Q z p k) := by
    apply checkSome _ i.succ
    apply checkSome _ (i.ap ident.left).succ
    let c := (powerPC w.left).ap ident.left.left
    let t := i.ap ident.left.left
    let e := y.ap ident.left.left
    let d := r.ap ident.left.left
    let z := x.ap ident.left.left
    exact (Check.eq (ident.left.right.add ((c.add c).add c)) t).both
      ((Check.eq (ident.right.add c) t).both
        ((equalPrefix e d (u.len z ident.left.right)).both
          (equalPrefix e d (u.len z ident.right)).neg))
  have q := powerPC w.left
  apply Check.both (Check.eq w (w.left.pair w.right))
  apply Check.both
  · simp only [←Counting.mul_eq,Limit.mul_bridge]
    exact Check.eq i (w.right.add (mulPC j (q.add q)))
  apply v.congr
  intro z
  constructor
  · rintro ⟨p,_,k,_,a⟩
    exact ⟨p,k,a⟩
  rintro ⟨p,k,d,e,r⟩
  exact ⟨p,ltS.mpr (ll (leP _ _) (.inl d)),k,ltS.mpr (ll (leP _ _) (.inl e)),d,e,r⟩

theorem ambiguous (v : Record o H V) (n : Computes o f) (h : Computes o a)
    (k : Computes o b) (w : Computes o g) :
    Check o (fun z => Spacing.Ambiguous (H z) (fun i j => sample (V z i j))
      (f z) (a z) (b z) (g z)) := by
  apply checkSome _ k
  apply checkSome _ (n.ap ident.left)
  apply checkSome _ (h.ap ident.left.left)
  apply checkSome _ (h.ap ident.left.left.left)
  let z := (ident (M:=M) (o:=o)).left.left.left.left
  exact v.offends z (v.words z (n.ap z) ident.left.right)
    (v.words z ident.left.left.right.succ ident.right)
    ident.left.left.left.right.succ ident.left.left.right.succ (w.ap z)

end Record
end Allocation
end Visits
end MartinLR.Transfer
