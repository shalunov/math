import RR.ModelOutside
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

variable {w t : N M} {X Y : N M → N M → Real M}
variable {F : N M → Real M → Real M} {Z : Real M → Prop}
namespace Grid
variable (g : Grid n w)

def success (F : N M → Real M → Real M) (X : N M → N M → Real M) (t : N M)
    (Z : Real M → Prop) (s j : N M) := Z (g.result F X t s j)

theorem successD (d : FamilyD M F) (x : LawsD X) (p : Region M Z) (t : N M) :
    SeqDef M (g.success F X t Z) :=
  fun i j => p (g.resultD d x t i j)

def totalHits (F : N M → Real M → Real M) (X : N M → N M → Real M) (m t : N M)
    (Z : Real M → Prop) := area (volume w n) m (g.success F X t Z)

theorem at_trials (d : FamilyD M F) (p : Region M Z) (x : LawsD X) (y : LawsD Y)
    (same : ∀ j, j < n → j ≠ i → X j = Y j)
    (a : i < n) (v : s < volume w n) (m t : N M) :
    g.trialsAt (g.success F Y t Z) i m s =
      trials (g.outside F X s i) n t m w (Y i) Z := by
  let R := fun j k => g.success F Y t Z (g.set s i k) j
  have r : SeqDef M R :=
    fun j k => g.successD d y p t (g.setD (Num.const s) (Num.const i) k) j
  have q : Inside (fun j => tally (R j) w) :=
    graph_exists (tallyD (P:=fun z => R (asN M z))
      (r (Num.norm (V.root M)).up (Num.norm (V.last _))) (Num.const _))
  apply sigma_eq q (Lottery.trials_in (g.outsideD d x s i) p (LawsD.row y i) n t w)
  intro j _
  have q' : LocalPred M (R j) := SeqDef.row (F:=R) r j
  have h : LocalPred M (fun k => Event (g.outside F X s i) n t Z j (Y i k)) :=
    fun k => eventD (g.outsideD d x s i) p _ _ (Num.const _) (y (Num.const _) k)
  have e (k) (l : k < w) : R j k ↔ Event (g.outside F X s i) n t Z j (Y i k) := by
    unfold R success Event
    rw [g.at_other d x y same a v l t j]
  exact anti (tally_mono q' h (fun k l => (e k l).mp)) (tally_mono h q' (fun k l => (e k l).mpr))

theorem one_law (d : FamilyD M F) (f : Increasing F) (p : Region M Z) (z : Inc Z)
    (x : LawsD X) (y : LawsD Y) (same : ∀ j, j < n → j ≠ i → X j = Y j)
    (a : i < n) (q : Diff w k (X i) (Y i)) (m t : N M) :
    times w (g.totalHits F X m t Z) ≤
      plus (times w (g.totalHits F Y m t Z)) (times (volume w n) k) := by
  have r : SeqDef M (g.success F X t Z) := g.successD d x p t
  have h : SeqDef M (g.success F Y t Z) := g.successD d y p t
  have v := g.trials_in h i m
  rw [totalHits,totalHits,←g.independent r a,←g.independent h a,spread,spread,times,
    ←sigma_add v (inside_const k)]
  apply sigma_mono (g.trials_in r i m) (inside_add v (inside_const k))
  intro s u
  rw [g.at_trials d p x x (fun _ _ _ => rfl) a u,g.at_trials d p x y same a u]
  exact shared_law (g.outsideD d x s i) (g.outside_inc f X s i) (g.outside_switch F X s i)
    p z (LawsD.row x i) (LawsD.row y i) q m t

end Grid

end Lottery

end Listing
end RR.Internal
