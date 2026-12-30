import FirstJump.Internal.Estimates.FixedStep

/-! Direct uniform separation at every sufficiently fine resolution for
each arbitrarily large internal depth. No scheme compatibility input is
used in this argument. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Coding.Internal RR.Internal.Reading
variable {H : N M → Real M → N M → Fn M}
variable {T Z : Real M → Real M} {t : Frame M} {q : Selector M}
  {n d k : N M} {x : Real M} {a : Dyad M}
open Dyad
variable {i j : N M}

theorem segment_bound {F : N M → Dyad M} (h : InternalSeq F)
    (e : ∀ m, m < j → F (S m) ≤ F m + ⟨k,m⟩) (p : i ≤ j) :
    F j ≤ F i + tail k i := by
  have v : F j + tail k j ≤ F i + tail k i := by
    apply D.ind (r:=fun l => i ≤ l → l ≤ j → F l + tail k l ≤ F i + tail k i)
      _ _ _ j p (refl _)
    · let m := Num.norm (V.root M)
      have y : Dyad.Valid (base M) (fun z => tail k (asN M z)) := ⟨Num.const _,m⟩
      exact ((Num.const _).le m).imp ((m.le (Num.const _)).imp
        (((h m).plusD y).le (Dyad.Valid.const _)))
    · intro t _
      rw [anti t (zle _)]
      exact le_self _
    intro l ih b c
    rcases b with u|u
    · rw [u]
      exact le_self _
    exact le_le (upper_step (e l (Sle.mp c))) (ih (ltS.mp u) (le_of_lt (Sle.mp c)))
  exact le_le (add_right _ _) v

theorem joint_costs (h : Majorant H) (j n : N M) :
    Later fun p => ∀ i, i < j →
      Frame.Cost p i 1 (width (Coding.Internal.plan H) i) (envelope H i n p) := by
  have z := finite_later (P:=fun i p => stretch (drift H i n p) i ≤
      stretch (Coding.Internal.mass p) (width (Coding.Internal.plan H) i))
    (fun i p => (stretchD (driftD h.internal i (Num.const n) p) i).le
      (stretchD (Coding.Internal.massD p) (((FnV.fixed (clock h.internal).inside).call i).hi.lo)))
    j (fun i _ => drift_bound h i n)
  apply z.map
  intro p v i l
  unfold Frame.Cost ev
  rw [envelope_mass h.internal,stretch_assoc 1]
  exact v i l

def driftPrice (a : Dyad M) := freeCost a 1
def startPrice (a : Dyad M) (H : N M → Real M → N M → Fn M) (d : N M) :=
  freeCost a (states H d)

theorem grid_tail (h : Majorant H) (a : Dyad M) (n : N M) (l : i ≤ j) :
    Later fun p => ∀ (t : Frame M), t.level = p →
      ∀ T Z : Real M → Real M, Joint T Z a →
      ∀ x q, t.Legal T q → q.Matches Z →
        t.mean H n x q j ≤ (⟨startPrice a H i,n⟩ : Dyad M) + tail (driftPrice a) i := by
  apply ((joint_costs h j n).both (initial_cost h i n)).map
  intro p v t u T Z law x q g z
  subst p
  have w : InternalSeq (t.mean H n x q) := Frame.mean_internal h.internal g n x
  have b := segment_bound (F:=t.mean H n x q) (k:=driftPrice a) w
    (fun r f => ((Frame.mean_change h.internal g x (v.1 r f)).joint law z).1) l
  exact le_le b (mono ((Frame.mean_initial h.internal g x v.2).joint law z) (le_self _))

def levelCut (a : Dyad M) (H : N M → Real M → N M → Fn M) (k : N M) :=
  rejectLevel (driftPrice a) k (startPrice a H)

theorem direct_separation (h : Majorant H) (a : Dyad M) (k : N M) :
    ∀ n, levelCut a H k ≤ n →
    ∀ j, startDepth (driftPrice a) k ≤ j →
    Later fun p => ∀ t : Frame M, t.level = p →
      ∀ T Z : Real M → Real M, Joint T Z a →
      ∀ x q, t.Legal T q → q.Matches Z → t.mean H n x q j ≤ Dyad.unit k := by
  intro n l j u
  apply (grid_tail h a n u).map
  intro p g t y T Z b x q v w
  have f : (⟨startPrice a H (startDepth (driftPrice a) k),n⟩ : Dyad M) < Dyad.unit (S k) :=
    vanishes (le_of_lt (Sle.mp l))
  have e : tail (driftPrice a) (startDepth (driftPrice a) k) < Dyad.unit (S k) :=
    vanishes (refl _)
  exact le_le (g t y T Z b x q v w) (le_le (mono (le_of f) (le_of e)) (two_halves _))

end FirstJump.Internal.Estimates
