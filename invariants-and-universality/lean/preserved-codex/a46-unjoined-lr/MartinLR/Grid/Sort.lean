import MartinLR.Grid.Lex
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 235000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Lex
open Computes RR.Internal.Cubical
variable {o F N' : Fn M}

def appendIf (w x : N M) := if lo w = 1 then insert x (hi w) else x

def scan (f : Fn M) (x n : N M) := iter 0 (fun i l => appendIf (f (cp x i)) l) n

theorem appendPC (u : Computes o f) (v : Computes o g) :
    Computes o (fun z => appendIf (f z) (g z)) :=
  (Check.eq u.left (kon 1)).choose (insertPC v u.right) v

theorem scanPC (u : Computes o f) (x : Computes o F) (n : Computes o N') :
    Computes o (fun z => scan f (F z) (N' z)) :=
  n.loop (s:=fun z i l => appendIf (f (cp (F z) i)) l) (kon _)
    (appendPC (u.ap ((x.ap ident.left).pair ident.right.left)) ident.right.right)

theorem scan_step (u : Inside f) (x : N M) :
    Step (fun i l => appendIf (f (cp x i)) l) := by
  intro Γ A I L i l
  have y := (FnV.fixed (appendPC (o:=Null M) ident.left ident.right).1).call
    (((FnV.fixed u).call ((Num.const x).cp i)).cp l)
  simp only [lo_cp,hi_cp] at y
  exact y

theorem more (u : Inside f) (x n : N M) :
    scan f x (S n) = appendIf (f (cp x n)) (scan f x n) := iter_succ _ (scan_step u x) _

theorem contains_scan (u : Computes o f) (x n w : N M) :
    Walk.contains (scan f x n) w ↔ ∃ i, i < n ∧ lo (f (cp x i)) = 1 ∧ hi (f (cp x i)) = w := by
  apply D.ind (r:=fun n => Walk.contains (scan f x n) w ↔
    ∃ i, i < n ∧ lo (f (cp x i)) = 1 ∧ hi (f (cp x i)) = w) _ _ _ n
  · let i := Num.norm (V.root M)
    let j := Num.norm (V.last (base M))
    have t := (FnV.fixed u.1).call ((Num.const x).cp j)
    apply D.iff (Walk.containsD ((FnV.fixed (scanPC u (kon x) ident).1).call i) (Num.const _))
    apply D.exN
    exact (j.lt i.up).and ((t.lo.eq (Num.const _)).and (t.hi.eq (Num.const _)))
  · rw [show scan f x 0 = 0 from iter_zero _ (scan_step u.1 x)]
    exact iff_of_false (Walk.contains_empty _) (fun ⟨_,l,_⟩ => lt0 _ l)
  intro j ih
  rw [more u.1,appendIf]
  have a : Walk.contains (scan f x j) w →
      ∃ i, i < S j ∧ lo (f (cp x i)) = 1 ∧ hi (f (cp x i)) = w := by
    intro h
    obtain ⟨i,t,v⟩ := ih.mp h
    exact ⟨i,ltS.mpr (le_of_lt t),v⟩
  constructor
  · split
    next b =>
      intro h
      rcases (contains_insert _ _ _).mp h with l|s
      · exact a l
      exact ⟨_,next _,b,s⟩
    exact a
  rintro ⟨i,l,p,q⟩
  rcases ltS.mp l with rfl|h
  · rw [ite_eq_left p,contains_insert]
    exact .inr q
  have e := ih.mpr ⟨i,h,p,q⟩
  split
  · exact (contains_insert _ _ _).mpr (.inl e)
  exact e

theorem sorted (u : Computes o f)
    (p : ∀ i, i < m → lo (f (cp x i)) = 1 → number n (hi (f (cp x i))) = i) :
    ordered n (scan f x m) := by
  apply D.ind (r:=fun j => j ≤ m → ordered n (scan f x j)) _ _ _ m (refl _)
  · let j := Num.norm (V.root M)
    exact (j.le (Num.const _)).imp (orderedD n ((FnV.fixed (scanPC u (kon _) ident).1).call j))
  · intro _
    rw [show scan f x 0 = 0 from iter_zero _ (scan_step u.1 x)]
    exact fun _ _ _ h => False.elim (lt0 _ (tll h (lo_le _)))
  intro j ih h
  have l := Sle.mp h
  have a := ih (le_of_lt l)
  rw [more u.1,appendIf]
  split
  next b =>
    apply ordered_insert a
    intro i t
    obtain ⟨k,r,g,e⟩ := (contains_scan u x j (look (scan f x j) i)).mp ⟨_,t,rfl⟩
    rw [←e,p k (IU823FO.trans r l) g,p _ l b]
    exact r
  exact a
end Schedule.Lex

end MartinLR.Grid
