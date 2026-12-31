import MartinLR.Transfer.Tails
import MartinLR.Transfer.Counting

/-! Successor defects. A variable internal number of guessed reports
pays its logarithm in the dyadic budget. This is uniform over every
guess program even when the row address is unbounded. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000


namespace Defects
open Counting
variable {P : N M → Real M → Prop}
  {I J T : Γ → N M} {X : Γ → Real M}

def Segment (P : N M → Real M → Prop) (a n : N M) (x : Real M) : Prop :=
  ∃ w, a ≤ w ∧ w < a+pow n ∧ P w x

theorem segmentD (d : ChoiceDef M P) (a : Num A I) (n : Num A J) (x : RV A X) :
    D A (fun u => Segment P (I u) (J u) (X u)) := by
  apply D.exN
  let w := Num.norm (V.last A)
  exact (a.up.le w).and ((w.lt (a.add (stretchD (Num.const _) n)).up).and (d w x.up))

theorem segment_price (d : ChoiceDef M P) (n b a : N M)
    (h : ∀ w, a ≤ w → w < a+pow n → Thin (P w) (b+n)) :
    Thin (Segment P a n) b := by
  revert b a
  apply D.ind (r:=fun n => ∀ b a, (∀ w, a ≤ w → w < a+pow n → Thin (P w) (b+n)) →
    Thin (Segment P a n) b) _ _ _ n
  · apply D.allN
    apply D.allN
    let b := (Num.norm (V.last (base M))).up
    let a := Num.norm (V.last (base M).up)
    let i := (Num.norm (V.root M)).up.up
    apply D.imp
    · apply D.allN
      let w := Num.norm (V.last (base M).up.up)
      apply (a.up.le w).imp
      apply (w.lt (a.add (stretchD (Num.const _) i)).up).imp
      apply D.exR
      exact IU821FO.costD d w.up (b.add i).up.up (RV.view (V.last _))
    apply D.exR
    let e := RV.view (V.last (base M).up.up)
    apply (boundD e b.up).and
    apply allR
    let x := RV.view (V.last (base M).up.up.up)
    exact (segmentD d a.up.up i.up.up x).imp (openD e.up b.up.up x)
  · intro b a h
    have z : a + pow 0 = S a := by rw [pow,stretch_zero]; exact plus_one a
    rw [z] at h
    have t := h a (refl _) (next _)
    rw [show b+0=b from p0 _] at t
    apply t.sub
    rintro x ⟨w,u,l,p⟩
    rw [z] at l
    rw [anti (ltS.mp l) u] at p
    exact p
  intro i ih b a h
  have z : a + pow (S i) = (a+pow i)+pow i := by
    rw [pow,stretch_s,plus_eq]; exact (IU821FO.add_assoc _ _ _).symm
  rw [z,show b+S i=S b+i by simp only [succ_add]; grind] at h
  have l := ih (S b) a (fun w v p => h w v (tll p (leP _ _)))
  have r := ih (S b) (a+pow i) (fun w v p => h w (ll (leP _ _) v) p)
  apply (l.either r).sub
  rintro x ⟨w,u,v,p⟩
  rw [z] at v
  rcases total (a+pow i) w with q|q
  · exact .inr ⟨w,q,v,p⟩
  exact .inl ⟨w,u,q,p⟩

abbrev Reports (M : Model.{u}) := N M → N M → N M → N M → Real M → Prop
variable {E : Reports M}
def Uniform (E : Reports M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {E' I J W : Γ → N M} {X : Γ → Real M},
    Num A E' → Num A I → Num A J → Num A W → RV A X →
      D A (fun z => E (E' z) (I z) (J z) (W z) (X z))
def Bad (E : Reports M) (e i : N M) (r : Real M) :=
  3 ≤ i ∧ ∃ j, Segment (E e i j) 0 i r
def Late (E : Reports M) (e : N M) (r : Real M) :=
  ∀ k, ∃ i, k < i ∧ Bad E e i r
def Exceptional (E : Reports M) (r : Real M) := ∃ e, Late E e r

theorem badD (d : Uniform E) (e : Num A T) (i : Num A I) (x : RV A X) :
    D A (fun z => Bad E (T z) (I z) (X z)) := by
  apply ((Num.const _).le i).and
  apply D.exN
  let j := Num.norm (V.last A)
  apply D.exN
  let w := Num.norm (V.last A.up)
  exact ((Num.const _).le w).and
    ((w.lt ((Num.const _).add (stretchD (Num.const _) i.up.up))).and
    (d e.up.up i.up.up j.up w x.up.up))
theorem lateD (d : Uniform E) : ChoiceDef M (Late E) := by
  intro Γ A I X e x
  apply D.allN
  apply D.exN
  let i := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.lt i).and (badD d e.up.up i x.up.up)

def cost (i j : N M) := cut (4*i+4*j) (j+2)
theorem budget {i : N M} (h : 3 ≤ i) (j : N M) :
    plus (ev i) (S j) + i ≤ cost i j := by
  have b : (j+2) + (plus (ev i) (S j) + i) ≤ 4*i+4*j := by
    rw [show (j+2)+(plus (ev i) (S j)+i) = 3 + (3*i+2*j) by
      simp only [ev,plus_eq,succ_add]; grind]
    rw [show 4*i + 4*j = (i+2*j)+(3*i+2*j) by grind]
    exact monoL _ (ll h (leP _ _))
  unfold cost
  apply drop_add (a:=j+2)
  rw [cut_eq (ll (leP _ _) b)]
  exact b

/-- The factor 2^i for the report and guessed word comes only once.
There is no factor for the number of words in an unbounded table. -/
theorem bad_price (ad : AD M) (d : Uniform E) (e i : N M)
    (law : ∀ j w, w < pow i → Thin (E e i j w) (cost i j)) :
    Thin (Bad E e i) (ev i) := by
  by_cases l : 3 ≤ i
  · have u : ChoiceDef M (fun j => Segment (E e i j) 0 i) := by
      intro Γ A J X j x
      apply D.exN
      let w := Num.norm (V.last A)
      exact ((Num.const _).le w).and ((w.lt (Num.const _)).and
        (d (Num.const _) (Num.const _) j.up w x.up))
    apply (thin_sum (k:=ev i) ad u ?_).sub (fun _ h => h.2)
    intro j
    apply segment_price (fun w x => d (Num.const _) (Num.const _) (Num.const _) w x)
    intro w _ q
    rw [show 0+pow i=pow i from zp _] at q
    exact cheaper (law _ _ q) (budget l j)
  exact empty_price (fun _ h => l h.1) _

theorem exceptional_null (ad : AD M) (d : Uniform E)
    (law : ∀ e i j w, w < pow i → Thin (E e i j w) (cost i j)) (k : N M) :
    Thin (Exceptional E) k := by
  apply thin_sum ad (lateD d)
  intro e
  apply (Energy.past_budget (P:=Bad E e) ad (fun i x => badD d (Num.const _) i x)
    (fun i => bad_price ad d e i (law e i)) (plus k (S e))).sub
  exact fun _ h => h _

end Defects
end MartinLR.Transfer
