import RR.ModelLawStep
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

/-- At the root of the coordinate tree the generator index is recovered
from the image coordinate. This embeds an arbitrary indexed family in
the recoding statement, even when the actual source has stabilizers. -/
theorem edge_number (r : Rays M) (i : N M) : r.tag (r.f i 0) = i :=
  (r.unique (s:=i) (i:=r.f i 0) (by rw [r.inv]; exact zle _)).symm

def origin (M : Model.{u}) := tape (fun i : N M => if i = 0 then 1 else 0)

theorem origin_bit (j : N M) : bit (origin M) j = 1 ↔ j = 0 := by
  have h : Inside (fun i : N M => if i = 0 then 1 else 0) :=
    graph_exists (Num.cond ((Num.norm (V.root M)).eq (Num.const _)) (Num.const _) (Num.const _))
  rw [origin,h.bit_tape]
  by_cases d : j = 0 <;> simp [d,Ne.symm nz]

def which (r : Rays M) (x : Real M) := minim (fun i => bit x (r.f i 0) = 1)
theorem whichD {X : Γ → Real M} (r : Rays M) (v : RV A X) :
    Num A (fun z => which r (X z)) := by
  apply minD (P:=fun z i => bit (X z) (r.f i 0) = 1)
  exact (bitD v.up (r.defn (Num.norm (V.last A)) (Num.const _))).eq (Num.const _)

theorem which_act (r : Rays M) (i : N M) : which r (r.act i (origin M)) = i := by
  let P := fun j => bit (r.act i (origin M)) (r.f j 0) = 1
  have u : LocalPred M P := fun j => (bitD (RV.const _) (r.defn j (Num.const _))).eq (Num.const _)
  have p : P i := by unfold P; rw [r.rule,origin_bit,r.inv]
  have q := (min_spec u ⟨i,p⟩).1
  change bit (r.act i (origin M)) (r.f (which r (r.act i (origin M))) 0) = 1 at q
  rw [r.rule,origin_bit] at q
  have e := congrArg (r.f i) q
  rw [r.inv] at e
  have t := congrArg r.tag e
  rwa [edge_number,edge_number] at t

def indexed (r : Rays M) (X : N M → Real M → Real M) (x y : Real M) := X (which r x) y
theorem indexedD {X : N M → Real M → Real M} (r : Rays M) (v : FamilyD M X) :
    BiD (indexed r X) := fun x y => v (whichD r x) y

def foldRows (c : Coins m) (q : Op M) (X : N M → Real M → Real M) (y : Real M) :=
  threshold (eight m) (five m) (c.draw y) (fun i => applyAt q i (X i (lane (S i) y)))

theorem fold_eq (u : 0 < m) (c : Coins m) (q : Op M) (X : N M → Real M → Real M) :
    update (moves u u) c q (indexed (west M) X) (origin M) = foldRows c q X := by
  funext y
  change threshold (eight m) (five m) (c.draw y)
    (fun i => applyAt q i (X (which (west M) ((west M).act i (origin M))) (lane (S i) y))) = _
  simp only [which_act]
  rfl

theorem rows_discrepancy {d b : N M} (ad : AD M) (c : Coins (pow d)) (q : Op M)
    {X Y : N M → Real M → Real M} (u : FamilyD M X) (v : FamilyD M Y) (f : Inside a)
    (w : ∀ i, i < eight (pow d) → Discrepancy (X i) (Y i) b (a i)) :
    Discrepancy (foldRows c q X) (foldRows c q Y)
      (plus b d) (sigma (eight (pow d)) a) := by
  have t := update_discrepancy (d:=d) (x:=origin M) (b:=b) ad
    (moves (pow_pos d) (pow_pos d)) c q rfl (indexedD (west M) u) (indexedD (west M) v) f
    (by
      intro i h
      change Discrepancy (X (which (west M) ((west M).act i (origin M))))
        (Y (which (west M) ((west M).act i (origin M)))) b (a i)
      rw [which_act]; exact w i h)
  rw [fold_eq,fold_eq] at t
  exact t

end Shift
end Lottery
end Listing
end RR.Internal
