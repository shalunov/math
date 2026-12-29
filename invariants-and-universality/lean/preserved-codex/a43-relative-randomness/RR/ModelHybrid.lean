import RR.ModelOneLaw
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

def mix (X Y : N M → N M → Real M) (i j l : N M) := if j < i then Y j l else X j l

theorem mixD (x : LawsD X) (y : LawsD Y) (i : N M) :
    LawsD (mix X Y i) := fun j l => chooseD (j.lt (Num.const i)) (y j l) (x j l)

theorem mixHitsD (d : FamilyD M F) (x : LawsD X) (y : LawsD Y)
    (p : Region M Z) (m t : N M) {J : Γ → N M} (i : Num A J) :
    Num A (fun z => g.totalHits F (mix X Y (J z)) m t Z) := by
  apply areaD (F:=fun z => g.success F (mix X Y (J z)) t Z) (Num.const _) (Num.const _)
  let s := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  let k := Num.norm (V.last A.up.up)
  apply p
  apply thresholdD (B:=fun z => g.observations F (mix X Y (J z.1.1)) (asN M z.1.2))
    (Num.const _) (Num.const _) j
  have a := g.getD s.up k
  exact d k (chooseD (k.lt i.up.up.up) (y k a) (x k a))

theorem mix0 (X Y : N M → N M → Real M) : mix X Y 0 = X := by
  funext j l
  exact ite_eq_right (lt0 _)

theorem mixEnd (d : FamilyD M F) (x : LawsD X) (y : LawsD Y) (t : N M) :
    g.result F (mix X Y n) t = g.result F Y t := by
  funext s j
  apply threshold_eq (LawsD.row (g.obsD d (mixD x y n)) s) (LawsD.row (g.obsD d y) s)
  intro i h
  rw [observations,mix,ite_eq_left h,observations]

theorem mix_same (X Y : N M → N M → Real M) (i j : N M) (h : j ≠ i) :
    mix X Y i j = mix X Y (S i) j := by
  funext k
  have l : (j < S i) = (j < i) :=
    propext ⟨fun q => (ltS.mp q).resolve_left h,fun q => trans q (next _)⟩
  unfold mix
  simp only [l]

theorem mix_diff (h : Diff w k (X i) (Y i)) :
    Diff w k (mix X Y i i) (mix X Y (S i) i) := by
  have q : mix X Y i i = X i := funext fun _ => ite_eq_right (ir _)
  have r : mix X Y (S i) i = Y i := funext fun _ => ite_eq_left (next _)
  rwa [q,r]

/-- Cross-multiplied one-sided product discrepancy. Each of the n
children has w equiprobable seeds, independently and with replacement.
The same j among m choices serves for every output coordinate. -/
theorem product_discrepancy (d : FamilyD M F) (f : Increasing F)
    (p : Region M Z) (z : Inc Z) (x : LawsD X) (y : LawsD Y) (v : Inside a)
    (q : ∀ i, i < n → Diff w (a i) (X i) (Y i)) (m t : N M) :
    times w (g.totalHits F X m t Z) ≤
      plus (times w (g.totalHits F Y m t Z)) (times (volume w n) (sigma n a)) := by
  let B := fun i => times w (g.totalHits F (mix X Y i) m t Z)
  have h : B 0 ≤ plus (B n) (times (volume w n) (sigma n a)) := by
    apply D.ind (r:=fun i => i ≤ n → B 0 ≤ plus (B i) (times (volume w n) (sigma i a)))
      _ _ _ n (refl _)
    · let i := Num.norm (V.root M)
      exact (i.le (Num.const _)).imp ((Num.const _).le
        ((timesD (Num.const _) (g.mixHitsD d x y p m t i)).add
          (timesD (Num.const _) (sigmaD i (FnV.fixed v)))))
    · intro _
      rw [sigma0 v,times_zero,p0]
      exact refl _
    intro i ih l
    have e := g.one_law d f p z (mixD x y i) (mixD x y (S i))
      (fun j _ => mix_same X Y i j) (Sle.mp l) (mix_diff (q i (Sle.mp l))) m t
    apply ll (ih (le_of_lt (Sle.mp l)))
    rw [sigmaS v,times_add,comm (times _ (sigma i a)),←add_assoc]
    exact monoL _ e
  have b : B n = times w (g.totalHits F Y m t Z) := by
    unfold B totalHits success
    rw [g.mixEnd d x y t]
  rw [b] at h
  simpa only [B,mix0] using h

end Grid

end Lottery

end Listing
end RR.Internal
