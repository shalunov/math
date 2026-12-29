import RR.ModelRect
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

open Reading
variable {U W r : Real M} {a' : Real M} {t l b : N M}
variable {B : Bi M} {G : Real M → Prop} {H : Real M → Real M}

def EnclosesFalse (B : Bi M) (i : N M) (U : Real M) :=
  ∀ x y, ¬bit (B x y) i = 1 → ∃ n, rect U n x y

def Slack (b k x y : N M) := plus (stretch (stretch y b) k) x ≤ stretch x k

def High (B : Bi M) (i : N M) (a : Real M) (m : N M) :=
  ∃ (U : Real M) (k : N M), EnclosesFalse B i U ∧ ∀ n, m ≤ n →
    Slack (precision i) k (stretch (amt universeSet a m n) n) (jointCost U a m n)

theorem enclosesD (h : BiD B) {I : Γ → N M} {X : Γ → Real M}
    (i : Num A I) (u : RV A X) :
    D A (fun z => EnclosesFalse B (I z) (X z)) := by
  apply D.allR
  apply D.allR
  let x := (RV.view (V.last A)).up
  let y := RV.view (V.last A.up)
  apply D.imp ((bitD (h x y) i.up.up).eq (Num.const _)).neg
  apply D.exN
  exact rectD u.up.up.up (Num.norm (V.last _)) x.up y.up

theorem highD (h : BiD B) {I J : Γ → N M} {X : Γ → Real M}
    (i : Num A I) (x : RV A X) (m : Num A J) :
    D A (fun z => High B (I z) (X z) (J z)) := by
  apply D.exR
  apply D.exN
  let u := (RV.view (V.last A)).up
  let k := Num.norm (V.last A.up)
  apply D.and (enclosesD h i.up.up u)
  apply D.allN
  let n := Num.norm (V.last A.up.up)
  have a := stretchD (amtD (univR M) x.up.up.up m.up.up.up n) n
  have b := costD u.up x.up.up.up m.up.up.up n
  have t : Num A.up.up.up (fun z => precision (I z.1.1.1)) :=
    ((Num.const _).add i.up.up.up.s).s.s
  exact (m.up.up.up.le n).imp
    (((stretchD (stretchD b t) k.up).add a).le (stretchD a k.up))

theorem high_congr (h : Agree x y m) (B : Bi M) (i : N M) :
    High B i x m ↔ High B i y m := by
  have r (P : Real M → Prop) (n) : amt P x m n = amt P y m n := by
    have g : onBlock P x m = onBlock P y m := by
      funext z;apply propext
      exact ⟨fun ⟨v,p⟩ => ⟨fun k l => (h k l).symm.trans (v k l),p⟩,
        fun ⟨v,p⟩ => ⟨fun k l => (h k l).trans (v k l),p⟩⟩
    rw [amt,g]; rfl
  have q (U : Real M) (n) : joint U x m n = joint U y m n := by
    funext z
    apply propext
    unfold joint
    apply exists_congr
    intro v
    apply exists_congr
    intro w
    exact and_congr Iff.rfl (and_congr
      ⟨fun a k l => (h k l).symm.trans (a k l),fun a k l => (h k l).trans (a k l)⟩ Iff.rfl)
  unfold High jointCost
  simp only [q,r]

theorem high_record (h : BiD B) :
    ∃ R, ∀ i m x, Trigger R i m x ↔ High B i x m := by
  let t := Num.norm (V.root M)
  obtain ⟨R,e⟩ := mark_set (fun i w => High B i (sample w) (lo w))
    (highD h t.lo (sampleD t.hi) t.hi.lo)
  refine ⟨R,fun i m x => ?_⟩
  rw [Trigger,bit_one]
  change Mark R i (Cyl x m) ↔ _
  rw [e,Cyl,lo_tab]
  exact (high_congr (agreeCyl (sample_mem _)) B i).symm

theorem no_slack {x' y' : N M} (h : Slack b k x' y') : stretch y' b ≤ x' :=
  cancel_stretch (ll (leP _ _) h)

end Lottery

end Listing
end RR.Internal
