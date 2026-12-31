import MartinLR.Transfer.Replace

/-! The affine cost through all internally many rows. The induction
invariant retains enough slack to pay each successive distortion. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000


open Counting RR.Internal.Cubical
open RR.Internal.Listing.Lottery (lane laneD lane_bit)
open FirstJump.Minima.Internal
namespace Affine

variable {P Q : Real M → Prop} {n m i j s d a b c : N M}
  {w : Fn M} {x y : Real M} {I J L : Γ → N M} {X Y : Γ → Real M}

def Aligned (j m : N M) (x y : Real M) :=
  ∀ k, k < m → j ≤ lo k → bit x k = bit y k
def Prefix (w : Fn M) (n j : N M) (x y : Real M) :=
  ∀ i, i < j → Bracket (factor i) (w i) (rank (lane i x) n) (rank (lane i y) n)
def Post (P : Real M → Prop) (w : Fn M) (m n j : N M) (y : Real M) :=
  ∀ x, Aligned j m x y → Prefix w n j x y → P x

theorem bracketD {T : Γ → N M} (d : Num A I) (w : Num A J) (x : Num A L) (y : Num A T) :
    D A (fun z => Bracket (I z) (J z) (L z) (T z)) :=
  (((timesD d y).add w).le (timesD (d.add (Num.const _)) (x.add (Num.const _)))).and
    ((timesD (d.add (Num.const _)) x).le (((timesD d (y.add (Num.const _))).add w).add (Num.const _)))

theorem postD (p : Region M P) (v : Inside w) (m n : N M) : ChoiceDef M (Post P w m n) := by
  intro Γ A I Y j y
  apply allR
  let x := RV.view (V.last A)
  let k := Num.norm (V.last A.up)
  apply D.imp
  · apply D.allN
    exact (k.lt (Num.const _)).imp ((j.up.up.le k.lo).imp
      ((bitD x.up k).eq (bitD y.up.up k)))
  refine D.imp ?_ (p x)
  apply D.allN
  exact (k.lt j.up.up).imp (bracketD (stretchD (Num.const _) k.s.s)
    ((FnV.fixed v).call k) (rankD (laneD k x.up) (Num.const _))
    (rankD (laneD k y.up.up) (Num.const _)))

theorem postIn (p : Region M P) (v : Inside w) (m n : N M) :
    Inside (fun j => size (Post P w m n j) m) := by
  apply graph_exists
  apply countD (P:=fun z => slice (Post P w m n (asN M z)) m)
  apply D.exR
  let y := RV.view (V.last (base M).up)
  exact ((Num.norm (V.last (base M))).up.eq (cylD y (Num.const _))).and
    (postD p v m n (Num.norm (V.root M)).up.up y)

theorem in_box (u : cp n n ≤ m) (h : j < n) : cp j n ≤ m := by
  apply ll _ u
  apply le_of_lt
  apply cp_lt
  rw [comm j n]
  exact strictR _ h

theorem at_lane (u : cp n n ≤ m) (h : j < n) {t : N M} (l : t < n) :
    cp j t < m := tll (cp_lt (strictR _ l)) (in_box u h)

theorem post_step (p : Region M P) (v : Inside w) (u : cp n n ≤ m)
    (h : j < n) (q : w j < pow n) :
    factor j * size (Post P w m n (S j)) m ≤
      (factor j+1)*size (Post P w m n j) m := by
  have r (i) : Region M (Post P w m n i) := fun y => postD p v m n (Num.const _) y
  apply one_lane (in_box u h) q (r j) (r (S j))
  intro y g a l t x b c
  apply g x
  · intro i e z
    have v := Sle.mp z
    exact (b _ e (le_of_lt v)).trans (l _ e (fun f => ne_of_lt v f.1.symm)).symm
  intro i e
  rcases ltS.mp e with rfl|e
  · have s : Agree (lane i x) (lane i a) n := by
      intro k d
      rw [lane_bit,lane_bit]
      exact b _ (at_lane u h d) (.inl (lo_cp _ _).symm)
    rwa [rank_agree s]
  have s : Agree (lane i y) (lane i a) n := by
    intro k d
    rw [lane_bit,lane_bit]
    exact l _ (at_lane u (IU823FO.trans e h) d)
      (fun f => ne_of_lt e ((lo_cp _ _).symm.trans f.1))
  rw [rank_agree s]
  exact c _ e

theorem numerical {x y z p : N M} (a : 0<p) (base : p*y+z ≤ p*(z+z))
    (step : ((p+p)+(p+p))*x ≤ (((p+p)+(p+p))+1)*y) :
    (p+p)*x+z ≤ (p+p)*(z+z) := by
  have u : y ≤ z+z := cancel_pos a (ll (leP _ _) base)
  have g : (p*x+p*x)+(p*x+p*x) ≤ (p*y+p*y)+(p*y+p*y)+y := by
    rw [show ((p+p)+(p+p))*x = (p*x+p*x)+(p*x+p*x) by grind,
      show (((p+p)+(p+p))+1)*y = (p*y+p*y)+(p*y+p*y)+y by grind] at step
    exact step
  rw [show (p+p)*x=p*x+p*x by grind,show (p+p)*(z+z)=p*(z+z)+p*(z+z) by grind]
  have q := zle z
  grind

theorem product_le {f : Fn M} (e : Inside f) (b : f 0 ≤ a)
    (s : ∀ j, j<n → factor j*f (S j) ≤ (factor j+1)*f j) :
    f n ≤ a+a := by
  have h : pow n*f n+a ≤ pow n*(a+a) := by
    apply D.ind (r:=fun i => i≤n → pow i*f i+a ≤ pow i*(a+a)) _ _ _ n (refl _)
    · let i := Num.norm (V.root M)
      let p := stretchD (Num.const 1) i
      exact (i.le (Num.const n)).imp
        (((timesD p ((FnV.fixed e).call i)).add (Num.const _)).le (timesD p (Num.const _)))
    · intro _
      rw [pow,stretch_zero,←mul_eq,←mul_eq,unit_times,unit_times]
      exact monoL _ b
    intro j ih l
    have t := s j (Sle.mp l)
    have eq (i : N M) : pow (S i) = pow i + pow i := stretch_s 1 _
    rw [factor,eq,eq] at t
    rw [eq]
    exact numerical (pow_pos _) (ih (le_of_lt (Sle.mp l))) t
  exact cancel_pos (pow_pos n) (ll (leP _ _) h)

theorem product_bound (p : Region M P) (q : Region M Q) (v : Inside w)
    (l : ∀ j, w j < pow n) (u : cp n n ≤ m)
    (forced : ∀ x y, Prefix w n n x y → Q y → P x) :
    size Q m ≤ size P m + size P m := by
  let f := fun i => size (Post P w m n i) m
  have r (i) : Region M (Post P w m n i) := fun y => postD p v m n (Num.const _) y
  have b : f 0 ≤ size P m := size_mono (r _) p _ fun y e =>
    e y (fun _ _ _ => rfl) (fun i t => (lt0 i t).elim)
  have h : size Q m ≤ f n := size_mono q (r _) _ fun y e x _ v => forced _ _ v e
  exact ll h (product_le (postIn p v m n) b (fun _ z => post_step p v u z (l _)))

end Affine
end MartinLR.Transfer
