import Directed.DigitRatio
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000

/-- Comparing twice one child count with the parent avoids any
division on empty conditioning cells. -/
def wins (f : Fn M) (i j v : N M) (X : Real M) (m d : N M) :=
  overlap f j i v X m < ev (overlap f j i v X (plus m d))

theorem winsD (h : Inside f) {r s t : Γ → N M} (a : Num A p) (b : Num A q)
    (v : Num A r) (u : RV A x) (m : Num A s) (d : Num A t) :
    IU823FO.D A (fun w => wins f (p w) (q w) (r w) (x w) (s w) (t w)) :=
  let o := overlapD h b a v u (m.add d)
  (overlapD h b a v u m).lt (o.add o)

theorem overlap_mono (h : Inside f) (j i v : N M) (X : Real M) (u : m ≤ n) :
    overlap f j i v X n ≤ overlap f j i v X m :=
  size_mono (blockR (cellR h _ _ _) _ _) (blockR (cellR h _ _ _) _ _)
    _ fun _ t => ⟨t.1.mono u,t.2⟩

theorem disjoint_counts (h : Inside f) (v : N M) (a : Agree X Y m)
    (u : m ≤ n) (l : n ≤ j) (s : Cyl X n ≠ Cyl Y n) :
    plus (overlap f j i v X n) (overlap f j i v Y n) ≤ overlap f j i v X m := by
  let P := cell f j i v
  let Q := fun z => onBlock P X n z ∨ onBlock P Y n z
  have d : Region M P := cellR h _ _ _
  have e : Region M Q := fun z => (blockR d X n z).or (blockR d Y n z)
  have t : size Q (span f j) = plus (overlap f j i v X n) (overlap f j i v Y n) := by
    apply size_add (blockR d X n) (blockR d Y n)
      (blockL (cellL _ _ _ _) X (ll l (leP _ _))) _ (fun _ => Iff.rfl)
    exact fun z p q => s ((cyl_eq p.1).trans (cyl_eq q.1).symm)
  rw [←t]
  apply size_mono e (blockR d X m)
  rintro z (p|p)
  · exact ⟨p.1.mono u,p.2⟩
  exact ⟨fun r b => (a r b).trans ((p.1.mono u) r b),p.2⟩

theorem wins_unique (h : Inside f) {v : N M} (a : Agree X Y m)
    (t : plus m d ≤ j) (x : wins f i j v X m d) (y : wins f i j v Y m d) :
    Cyl X (plus m d) = Cyl Y (plus m d) := by
  apply Classical.byContradiction
  intro s
  have p := disjoint_counts (i:=i) h v a (leP m d) t s
  unfold wins at x y
  rw [←overlap_move _ _ _ _ a] at y
  rcases total (overlap f j i v X (plus m d)) (overlap f j i v Y (plus m d)) with u|u
  · exact nlt (ll (monoR _ u) p) x
  exact nlt (ll (monoL _ (le_of_lt u)) p) y

def proposal (f : Fn M) (d i : N M) (Y : Real M) (w t : N M) :=
  ∃ X, Cyl X (lo w) = w ∧ Cyl X (plus (lo w) d) = t ∧
    ∃ n, ∀ j, n ≤ j → wins f i j (Cyl Y j) X (lo w) d

def predict (f : Fn M) (d i : N M) (Y : Real M) (w : N M) :=
  minim (proposal f d i Y w)

theorem proposalD (h : Inside f) (d : N M) {r : Γ → N M}
    (i : Num A p) (u : RV A x) (w : Num A q) (t : Num A r) :
    IU823FO.D A (fun z => proposal f d (p z) (x z) (q z) (r z)) := by
  apply IU823FO.D.exR
  let X := RV.view (V.last A)
  apply IU823FO.D.and ((cylD X w.up.lo).eq w.up)
  apply IU823FO.D.and ((cylD X (w.up.lo.add (Num.const d))).eq t.up)
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  let n := (Num.norm (V.last A.up)).up
  let j := Num.norm (V.last A.up.up)
  exact (n.le j).imp (winsD h i.up.up.up j (cylD u.up.up.up j)
    X.up.up w.up.up.up.lo (Num.const _))

theorem predictD (h : Inside f) (d : N M) : PredictD (predict f d) :=
  fun i x w => minD (P:=fun _ => proposal f d _ _ _)
    (proposalD h d i.up x.up w.up (Num.norm (V.last _)))

end Predictor

end Directed
