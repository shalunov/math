import MartinLR.Weighted.Signals
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {P : Real M → N M} {F U : Process M} {c₀ : Coins m} {k₀ d₀ : N M}

def lists (U : Process M) (n k d i w l : N M) (x : Real M) :=
  candidate (look (U l x)) n (pow i) k d w
def allWidths (c : Coins m) (U : Process M) (n k d i : N M) :=
  unionWidth c n (alphabet n) (lists U n k d i)

theorem listsD (u : Scalar U) (n k d : N M)
    {I W L : Γ → N M} {X : Γ → Real M}
    (i : Num A I) (w : Num A W) (l : Num A L) (x : RV A X) :
    D A (fun z => lists U n k d (I z) (W z) (L z) (X z)) := by
  have v := candidatePC (o:=Null M) ident.left (kon n) ident.right.left (kon k) (kon d) ident.right.right
  simpa only [lists,lo_cp,hi_cp] using v.localPred ((u l x).cp ((powD i).cp w))

theorem indicators (u : Scalar U) (n k d i : N M) : Indicators (lists U n k d i) :=
  fun w l x => listsD u n k d (Num.const _) w l x

theorem widthsD (c : Coins m) (u : Scalar U) (n k d : N M) :
    Scalar (allWidths c U n k d) := by
  intro Γ A i x a b
  let w := Num.norm (V.last A)
  let l := Num.norm (V.last A.up)
  apply sigmaD (F:=fun z j => encountered c n (lists U n k d (i z)) j (x z)) (Num.const _)
  apply Num.cond (p:=fun z : Γ × M.obj => ever c n (lists U n k d (i z.1) (asN M z.2)) (x z.1))
    _ (Num.const _) (Num.const _)
  exact D.exN (((Num.const _).le l).and ((l.le (Num.const _)).and
    (listsD u n k d a.up.up w.up l b.up.up)))

theorem total_width (c : Coins m) (u : Scalar U) (n k d i : N M) (x : Real M) :
    allWidths c U n k d i x ≤ pow n := by
  let H := fun w => ever c n (lists U n k d i w) x
  have e : LocalPred M H := fun w => D.exN (((Num.const n).le (Num.norm (V.last _))).and
    (((Num.norm (V.last _)).le (Num.const c.width)).and
      (listsD u n k d (Num.const i) w.up (Num.norm (V.last _)) (RV.const x))))
  change sigma (alphabet n) (fun w => if H w then 1 else 0) ≤ _
  rw [tally_eq]
  apply (tally_card e _).subset (level_count n)
  rintro _ ⟨⟨_,_,_,a⟩,_⟩
  exact a.1

/-- A finite terminal ordering law, and its dyadic clopen tables at each
earlier level. F is the terminal weight field. U stores a complete finite
code at each cell in the range n through c.width. -/
structure FiniteLaw (c : Coins m) (F U : Process M) (n k d : N M) : Prop where
  initial : n ≤ c.width
  terminal : Scalar F
  finalBits : ∀ g, g < k → Window c.width (F g)
  support : ∀ x g, g < k → F g x ≠ 0 → Ordering n g
  budget : ∀ x, sigma k (atTape F x) ≤ pow d
  encoded : Scalar U
  known : ∀ l, Window l (U l)
  cells : ∀ l x, n ≤ l → l ≤ c.width →
    ∃ R E, Cell R (projected c F l x) (look (U l x)) E n k (plus d c.width)

theorem FiniteLaw.conditional (a : FiniteLaw c₀ F U n k₀ d₀)
    (p : Measured P) (w : Window n P) (i : N M) :
    dot c₀ (allWidths c₀ U n k₀ (plus d₀ c₀.width) i) P ≤
      stretch (times (three M) (Energy.mass c₀ P)) i := by
  by_cases b : pow i = pow n
  · have r := dot_le c₀ (Scalar.row (widthsD c₀ a.encoded n k₀ (plus d₀ c₀.width)) i)
      (constM (pow n)) p (total_width c₀ a.encoded n k₀ _ i)
    rw [const_dot c₀ p (pow n),←b,power_left] at r
    apply ll r
    apply stretch_mono
    rw [three,timesS]
    exact leQ _ _
  apply conditional_width (U:=topWeight F n (pow i) k₀) (d₀:=d₀)
    (topScalar a.terminal _ _ _) (fun _ _ => topWindow a.terminal a.finalBits _ _ _) p w
    a.initial (indicators a.encoded _ _ _ i)
  · intro j l x y t h
    unfold lists at *
    rwa [←a.known l x y t]
  · intro j l x _ u v r
    obtain ⟨R,E,h⟩ := a.cells l x u v
    have z : m = pow c₀.width := Card.eq (P:=Level c₀.width)
      ⟨_,(look_in c₀.list).repr.choose_spec ▸ c₀.full⟩ (level_count _)
    have eq : times m (pow d₀) = pow (plus d₀ c₀.width) := by
      rw [congrArg (fun l => times l (pow d₀)) z,power_left,pow,pow,stretch_assoc]
    rw [top_projection c₀ a.terminal,eq]
    exact h.signal (r.2.resolve_left b).2
  · intro x
    have r := score_sum (tapeIn a.terminal x) (a.support x) (pow i) (alphabet n)
    rw [times_comm (pow d₀)]
    exact ll r (left_mono _ (a.budget _))

end MartinLR.Weighted
