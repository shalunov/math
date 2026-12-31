import MartinLR.Grid.Navigate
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

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

/-- Full-array support lists, with the tape use determined by l, not by
the later crossing stage at which l becomes eligible. -/
def lists (g : Fn M) (X : Real M) (z : N M) := g (cp (Cyl X (hi (lo z))) z)

theorem listsPC (u : Computes o g) (x : Computes o (IU823FO.bit X)) :
    Computes o (lists g X) :=
  u.ap ((Computes.tab (r:=fun _ => IU823FO.bit X) ident.left.right (x.ap ident.right)).pair ident)

def source (g : Fn M) (b : N M) := lists g (sample b)
theorem sourcePC (u : Computes o g) (b : Computes o B) (f : Computes o F) :
    Computes o (fun z => source g (B z) (F z)) :=
  u.ap ((Computes.tab (r:=fun i => IU823FO.bit (sample (B i))) f.left.right
    (samplePC (b.ap ident.left) ident.right)).pair f)

theorem multiPC {p : N M → Fn M} (v : Computes o (fun z => p (lo z) (hi z)))
    (b : Computes o B) (f : Computes o F) (n : Computes o G) :
    Computes o (fun z => gather (p (B z)) (F z) (G z)) := by
  apply n.loop (s:=fun z i y => concat y (p (B z) (cp (F z) i))) (kon 0)
  apply concatPC ident.right.right
  apply (v.ap ((b.ap ident.left).pair ((f.ap ident.left).pair ident.right.left))).cong
  intro i
  simp only [lo_cp,hi_cp]

theorem opinionsPC (u : Computes o g) :
    Computes o (fun z => descriptions (source g (lo z)) (hi z)) := by
  have c : Computes o (fun z => allowed (source g (lo z)) (hi z)) :=
    (Check.le ident.right.right ident.right.left.left).choose (sourcePC u ident.left ident.right) (kon 0)
  exact (Check.le ident.right.left.left ident.right.right).choose
    (multiPC (p:=fun b => allowed (source g b)) c ident.left
      (ident.right.left.left.pair ident.right.right) ident.right.left.right.succ) (kon 0)

theorem fullPC' (u : Computes o g) (b : Computes o B) (n : Computes o F)
    (a : Computes o G) (s : Computes o V) :
    Computes o (fun z => full (source g (B z)) (F z) (G z) (V z)) :=
  multiPC (p:=fun b => descriptions (source g b)) (opinionsPC u) b (n.pair a) s.succ

theorem gather_eq {o' : Fn M} (u : Computes o f) (v : Computes o' g)
    (h : ∀ i, i < n → f (cp z i) = g (cp z i)) :
    gather f z n = gather g z n := by
  apply D.ind (r:=fun j => j ≤ n → gather f z j = gather g z j) _ _ _ n (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp (((FnV.fixed (gatherPC u (kon z) ident).1).call i).eq
      ((FnV.fixed (gatherPC v (kon z) ident).1).call i))
  · intro _
    rw [gather,gather,iter_zero _ (gatherStep u.1 _),iter_zero _ (gatherStep v.1 _)]
  intro i ih t
  have e := ih (le_of_lt (Sle.mp t))
  unfold gather at e ⊢
  rw [iter_succ _ (gatherStep u.1 _),iter_succ _ (gatherStep v.1 _),e,h i (Sle.mp t)]

theorem lists_comp (u : Computes (IU823FO.bit w) g) (X : Real M) :
    Computes (IU823FO.bit (join w X)) (lists g X) :=
  listsPC (Computes.trans (show Computes _ _ from join_l w X) u) (join_r _ _)

theorem full_same (u : Computes (IU823FO.bit w) g) (q : Agree X Y s) (n a : N M) :
    full (lists g X) n a s = full (lists g Y) n a s := by
  apply gather_eq (descriptionsPC (lists_comp u X)) (descriptionsPC (lists_comp u Y))
  intro l hl
  simp only [descriptions,lo_cp,hi_cp]
  split
  · apply gather_eq (allowedPC (lists_comp u X)) (allowedPC (lists_comp u Y))
    intro j _
    simp only [allowed,lists,lo_cp,hi_cp,cyl_eq (q.mono (ltS.mp hl))]
  rfl
end Schedule.Replay
end MartinLR.Grid
