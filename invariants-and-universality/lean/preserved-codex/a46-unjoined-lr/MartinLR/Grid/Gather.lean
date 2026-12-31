import MartinLR.Grid.Gate
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 260000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Walk
open Computes
variable {o A' B G : Fn M}

def contains (l x : N M) := ∃ i, i < lo l ∧ look l i = x
def cells (l s i : N M) := if i < lo l then look l i else look s (cut i (lo l))
def concat (l s : N M) := tab (lo l+lo s) (cells l s)

theorem cellsPC (u : Computes o f) (v : Computes o g) (a : Computes o A') :
    Computes o (fun i => cells (f i) (g i) (A' i)) :=
  a.iflt u.left (u.look a) (v.look (a.cut u.left))

theorem concatPC (u : Computes o f) (v : Computes o g) :
    Computes o (fun i => concat (f i) (g i)) :=
  Computes.tab (r:=fun i => cells (f i) (g i)) (u.left.add v.left)
    (cellsPC (u.ap ident.left) (v.ap ident.left) ident.right)

theorem containsD {L V : Γ → N M} (l : Num A L) (v : Num A V) :
    D A (fun z => contains (L z) (V z)) := by
  let i := Num.norm (IU823FO.V.last A)
  apply D.exN
  exact (i.lt l.up.lo).and ((l.up.look i).eq v.up)

theorem contains_concat (l s x : N M) :
    contains (concat l s) x ↔ contains l x ∨ contains s x := by
  have a : Inside (cells l s) := (cellsPC (o:=Null M) (kon l) (kon s) ident).1
  simp only [contains,concat,lo_tab]
  constructor
  · rintro ⟨i,h,e⟩
    rw [look_tab a h,cells] at e
    split at e
    next t => exact .inl ⟨i,t,e⟩
    next t =>
      obtain ⟨j,rfl⟩ := apart ((total (lo l) i).resolve_right t)
      rw [cut_plus] at e
      exact .inr ⟨j,(split_lt _ _).resolve_right (fun b => nlt (monoR _ b) h),e⟩
  rintro (⟨i,t,e⟩|⟨i,t,e⟩)
  · have h : i < lo l + lo s := tll t (leP _ _)
    exact ⟨i,h,by rw [look_tab a h,cells,ite_eq_left t,e]⟩
  have h : plus (lo l) i < lo l + lo s := strictR _ t
  exact ⟨_,h,by rw [look_tab a h,cells,ite_eq_right (nlt (leP _ _)),cut_plus,e]⟩

def gather (f : Fn M) (z n : N M) :=
  iter 0 (fun i b => concat b (f (cp z i))) n

theorem gatherPC (u : Computes o f) (z : Computes o A') (n : Computes o B) :
    Computes o (fun i => gather f (A' i) (B i)) :=
  n.loop (s:=fun j i b => concat b (f (cp (A' j) i))) (kon 0)
    (concatPC ident.right.right (u.ap ((z.ap ident.left).pair ident.right.left)))

theorem gatherStep (u : Inside f) (z : N M) :
    Step (fun i b => concat b (f (cp z i))) := by
  intro Γ A I B i b
  have a := (concatPC (o:=Null M) ident.left ident.right).1
  have y := (FnV.fixed a).call (b.cp ((FnV.fixed u).call ((Num.const z).cp i)))
  simp only [lo_cp,hi_cp] at y
  exact y

theorem contains_gather (u : Computes o f) (z n x : N M) :
    contains (gather f z n) x ↔ ∃ i, i < n ∧ contains (f (cp z i)) x := by
  have a : Step (fun i b => concat b (f (cp z i))) := gatherStep u.1 z
  apply D.ind (r:=fun n => contains (gather f z n) x ↔
    ∃ i, i < n ∧ contains (f (cp z i)) x) _ _ _ n
  · let i := Num.norm (V.root M)
    let j := Num.norm (V.last (base M))
    have t := ((FnV.fixed (gatherPC u (kon z) ident).1).call i)
    apply D.iff (containsD t (Num.const _))
    apply D.exN
    exact (j.lt i.up).and (containsD ((FnV.fixed u.1).call ((Num.const _).cp j)) (Num.const _))
  · unfold gather
    rw [iter_zero _ a]
    exact iff_of_false (fun ⟨_,l,_⟩ => lt0 _ (tll l (lo_le _))) (fun ⟨_,l,_⟩ => lt0 _ l)
  intro i ih
  rw [show gather f z (S i) = concat (gather f z i) (f (cp z i)) from iter_succ _ a _,
    contains_concat,ih]
  constructor
  · rintro (⟨j,l,h⟩|h)
    · exact ⟨j,ltS.mpr (le_of_lt l),h⟩
    exact ⟨i,next i,h⟩
  rintro ⟨j,l,h⟩
  rcases ltS.mp l with rfl|g
  · exact .inr h
  exact .inl ⟨j,g,h⟩
end Schedule.Walk

end MartinLR.Grid
