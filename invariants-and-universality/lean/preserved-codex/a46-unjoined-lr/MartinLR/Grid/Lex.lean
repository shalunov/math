import MartinLR.Grid.Deterministic
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 265000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Lex
open Computes RR.Internal.Cubical
variable {o : Fn M}

theorem numberPC (u : Computes o f) (v : Computes o g) :
    Computes o (fun i => number (f i) (g i)) := by
  have k := ident (o:=o) |>.right.right
  have h := k.add k
  apply Computes.loop (s:=fun j => appendBit (sample (g j))) u (kon 0)
  refine ((Check.eq (samplePC (v.ap ident.left) ident.right.left) (kon 0)).choose h h.succ).cong
    (fun i => ?_)
  unfold appendBit ev
  split <;> rfl

def Codes (f : Fn M) := ∀ n i, i < pow n →
  Level n (f (cp n i)) ∧ number n (f (cp n i)) = i

theorem codes (o : Fn M) : ∃ f : Fn M, Computes o f ∧ Codes f := by
  let P := fun z w : N M => ¬(hi z < pow (lo z) ∧
    ¬(Level (lo z) w ∧ number (lo z) w = hi z))
  have d : Check o (fun z => P (lo z) (hi z)) :=
    ((Check.lt ident.left.right (powerPC ident.left.left)).both
      ((levelPC ident.left.left ident.right).both
        (Check.eq (numberPC ident.left.left ident.right) ident.left.right)).neg).neg
  have e (z : N M) : ∃ w, P z w := by
    by_cases t : hi z < pow (lo z)
    · obtain ⟨w,p⟩ := number_onto t
      exact ⟨w,fun b => b.2 p⟩
    exact ⟨0,fun b => t b.1⟩
  obtain ⟨f,h,t⟩ := choose_check (P:=P) d e
  refine ⟨f,h,fun n i b => ?_⟩
  have z := t (cp n i)
  simp only [P,lo_cp,hi_cp] at z
  exact not_not.mp (fun r => z ⟨b,r⟩)

theorem recovers (v : Codes f) (a : Level n x) :
    f (cp n (number n x)) = x := by
  obtain ⟨h,e⟩ := v n (number n x) (rank_bound _ _)
  exact number_inj _ _ h a e

def ordered (n l : N M) :=
  ∀ i j, i < j → j < lo l → number n (look l i) < number n (look l j)

theorem orderedD {I : Γ → N M} (n : N M) (l : Num A I) :
    D A (fun z => ordered n (I z)) := by
  let i := Num.norm (V.last A)
  let j := Num.norm (V.last A.up)
  apply D.allN
  apply D.allN
  exact (i.up.lt j).imp ((j.lt l.up.up.lo).imp
    ((rankD (sampleD (l.up.up.look i.up)) (Num.const n)).lt
      (rankD (sampleD (l.up.up.look j)) (Num.const n))))

theorem inj (u : ordered n m) : OneOne (look m) (lo m) := by
  intro i j t s e
  rcases total i j with (v|v)|v
  · exact v
  · have w := u i j v s
    rw [e] at w
    exact False.elim (ir _ w)
  have w := u j i v t
  rw [e] at w
  exact False.elim (ir _ w)

def insert (l x : N M) := tab (S (lo l)) (fun i => if i < lo l then look l i else x)

theorem insertPC (u : Computes o f) (v : Computes o g) :
    Computes o (fun i => insert (f i) (g i)) :=
  Computes.tab (r:=fun z i => if i < lo (f z) then look (f z) i else g z) u.left.succ
    (ident.right.iflt (u.ap ident.left).left ((u.ap ident.left).look ident.right)
      (v.ap ident.left))

theorem insert_at (l x i : N M) (t : i < S (lo l)) :
    look (insert l x) i = if i < lo l then look l i else x := by
  have a : Inside (fun j => if j < lo l then look l j else x) :=
    (ident (o:=Null M) |>.iflt (kon (lo l)) ((kon l).look ident) (kon x)).1
  exact look_tab a t

theorem contains_insert (l x y : N M) :
    Walk.contains (insert l x) y ↔ Walk.contains l y ∨ x = y := by
  rw [Walk.contains,show lo (insert l x) = S (lo l) from lo_tab _ _]
  constructor
  · rintro ⟨j,t,e⟩
    rw [insert_at _ _ _ t] at e
    split at e
    next b => exact .inl ⟨_,b,e⟩
    exact .inr e
  rintro (⟨j,h,e⟩|e)
  · have p := ltS.mpr (le_of_lt h)
    exact ⟨j,p,by rw [insert_at _ _ _ p,ite_eq_left h,e]⟩
  exact ⟨_,next _,by rw [insert_at _ _ _ (next _),ite_eq_right (ir _),e]⟩

theorem ordered_insert (a : ordered n m)
    (b : ∀ i, i < lo m → number n (look m i) < number n x) :
    ordered n (insert m x) := by
  intro i j t h
  rw [show lo (insert m x) = S (lo m) from lo_tab _ _] at h
  have q := tll t (ltS.mp h)
  rw [insert_at _ _ _ (IU823FO.trans t h),ite_eq_left q,insert_at _ _ _ h]
  split
  next l => exact a _ _ t l
  exact b _ q
end Schedule.Lex

end MartinLR.Grid
