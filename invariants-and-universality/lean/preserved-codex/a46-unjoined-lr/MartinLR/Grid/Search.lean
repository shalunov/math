import MartinLR.Grid.Probe
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 220000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

/-- An unbounded deterministic search that halts at a fixed point. -/
def it (f : Fn M) (v n : N M) := iter v (fun _ => f) n
def Reaches (f : Fn M) (v y : N M) := ∃ n, it f v n = y
def Halts (f : Fn M) (v : N M) := ∃ y, Reaches f v y ∧ f y = y

theorem itPC (u : Computes o f) (v : Computes o V) (n : Computes o B) :
    Computes o (fun i => it f (V i) (B i)) :=
  n.loop (s:=fun _ _ => f) v (u.ap ident.right.right)

theorem itD {T I : Γ → N M} (u : Inside f) (v : Num A T) (n : Num A I) :
    Num A (fun i => it f (T i) (I i)) :=
  Num.iter (s:=fun _ _ => f) v n ((FnV.fixed u).call (Num.norm (IU823FO.V.last A.up)))

theorem haltsD {I : Γ → N M} (u : Inside f) (v : Num A I) :
    D A (fun i => Halts f (I i)) := by
  let y := Num.norm (IU823FO.V.last A)
  apply D.exN
  apply D.and _ (((FnV.fixed u).call y).eq y)
  exact D.exN ((itD u v.up.up (Num.norm (IU823FO.V.last A.up))).eq y.up)

theorem start (u : Inside f) (x) : it f x 0 = x :=
  iter_zero _ (fun _ i => (FnV.fixed u).call i)

theorem more (u : Inside f) (x i) : it f x (S i) = f (it f x i) :=
  iter_succ _ (fun _ i => (FnV.fixed u).call i) _

theorem follow (u : Inside f) (x i j) :
    it f x (i+j) = it f (it f x i) j := by
  apply D.ind (r:=fun j => it f x (i+j) = it f (it f x i) j) _ _ _ j
  · let y := Num.norm (V.root M)
    exact (itD u (Num.const _) ((Num.const i).add y)).eq (itD u (Num.const _) y)
  · rw [show i+0 = i from p0 _,start u]
  intro n ih
  rw [show i+S n = S (i+n) from ps _ _,more u,more u,ih]

theorem stays (u : Inside f) (h : f x = x) (i) : it f x i = x := by
  apply D.ind (r:=fun i => it f x i = x) _ (start u _) _ i
  · exact (itD u (Num.const _) (Num.norm (V.root M))).eq (Num.const _)
  intro j ih
  rw [more u,ih,h]

theorem reach (u : Inside f) (e : f x = y) (v : Reaches f y z) : Reaches f x z := by
  obtain ⟨i,w⟩ := v
  exact ⟨1+i,by rw [follow u,show (1:N M) = S 0 from rfl,more u,start u,e,w]⟩

theorem halt (u : Inside f) (h : f x = x) : Halts f x := ⟨_,⟨0,start u _⟩,h⟩

theorem prepend (u : Inside f) (e : f x = y) (v : Halts f y) : Halts f x :=
  let ⟨_,q,r⟩ := v
  ⟨_,reach u e q,r⟩

def Search (f F : Fn M) := ∀ x, Reaches f x (F x) ∧ f (F x) = F x

theorem search (u : Computes o f) (v : ∀ x, Halts f x) :
    ∃ F, Computes o F ∧ Search f F := by
  let P := fun i j => it f i (lo j) = hi j ∧ f (hi j) = hi j
  have b : Check o (fun z => P (lo z) (hi z)) :=
    (Check.eq (itPC u ident.left ident.right.left) ident.right.right).both
      (Check.eq (u.ap ident.right.right) ident.right.right)
  have l (x) : ∃ y, P x y := by
    obtain ⟨y,⟨n,a⟩,e⟩ := v x
    exact ⟨cp n y,by unfold P; rw [lo_cp,hi_cp];exact ⟨a,e⟩⟩
  obtain ⟨h,r,d⟩ := choose_check (P:=P) b l
  exact ⟨_,r.right,fun x => ⟨⟨_,(d x).1⟩,(d x).2⟩⟩

theorem Search.fix (v : Search f F) (u : Inside f) (e : f x = x) : F x = x := by
  obtain ⟨i,t⟩ := (v x).1
  exact t.symm.trans (stays u e _)

theorem Search.step (v : Search f F) (u : Inside f) (e : f x = y) : F x = F y := by
  obtain ⟨i,p⟩ := (v x).1
  obtain ⟨j,q⟩ := reach u e (v y).1
  calc
    F x = it f x (i+j) := by rw [follow u,p,stays u (v x).2]
    _ = it f x (j+i) := by rw [show i+j = j+i from comm _ _]
    _ = F y := by rw [follow u,q,stays u (v y).2]
end Schedule.Replay
end MartinLR.Grid
