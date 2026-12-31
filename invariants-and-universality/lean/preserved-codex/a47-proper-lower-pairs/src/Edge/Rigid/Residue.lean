import Directed.Concrete
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge.Rigid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w q r x y z : N M} {a b c f o : Fn M}
variable {p p' : Γ → N M}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
open Directed.Product Directed.Product.Letter Directed.Product.PrimeRow
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

theorem offI (v : 0 < q) (x : N M) : Letter.offset q x < q :=
  (split_spec v x).1

theorem offD (q : N M) (v : Num A p) : Num A (fun z => Letter.offset q (p z)) :=
  (FnV.fixed (splitPC (o:=Null M) (kon q) ident).right.1).call v

theorem off_id (h : x < q) : Letter.offset q x = x := by
  have d := (split_pack h 0).2
  rwa [Letter.pack,times0,zp] at d

theorem off_shift (v : 0 < q) (j x : N M) :
    Letter.offset q (plus (times j q) x) = Letter.offset q x := by
  let k := block q x
  let y := Letter.offset q x
  have t : Letter.pack q (plus j k) y = plus (times j q) x := by
    rw [Letter.pack,times_comm,times_add,times_comm q j,times_comm q k,add_assoc]
    exact congrArg (plus (times j q)) (split_spec v x).2
  rw [←t]
  exact (split_pack (offI v x) (plus j k)).2

theorem off_multiple (v : 0 < q) (i : N M) : Letter.offset q (times i q) = 0 := by
  simpa only [p0,off_id v] using off_shift v i 0

theorem off_add (v : 0 < q) (x y : N M) :
    Letter.offset q (plus (Letter.offset q x) y) = Letter.offset q (plus x y) := by
  have a := off_shift v (block q x) (plus (Letter.offset q x) y)
  rw [← add_assoc, show plus (times (block q x) q) (Letter.offset q x) = x from
    (split_spec v x).2] at a
  exact a.symm

theorem off_plus (p : i < q) (h : j < q) : Letter.offset q (plus i j) = cyc q i j := by
  obtain ⟨a,e|e⟩ := cyc_spec p h
  · rw [e,off_id a]
  rw [e,comm]
  have t := off_shift (llt (zle _) p) 1 (cyc q i j)
  rwa [times_comm,times_one,off_id a] at t

theorem cyc_comm (q i j : N M) : cyc q i j = cyc q j i := by
  unfold cyc
  rw [comm]

theorem cyc_zero (h : i < q) : cyc q i 0 = i := by rw [cyc,p0,ite_eq_left h]

theorem cyc_assoc (p : i < q) (h : j < q) (l : k < q) :
    cyc q (cyc q i j) k = cyc q i (cyc q j k) := by
  have v := llt (zle _) p
  rw [←off_plus (cyc_spec p h).1 l,←off_plus p (cyc_spec h l).1,←off_plus p h,←off_plus h l,
    off_add v,add_assoc,comm i (Letter.offset _ _),off_add v,comm i]

def step (q x k : N M) := Letter.offset q (times k x)

theorem step_inside (q x : N M) : Inside (step q x) :=
  (splitPC (o:=Null M) (kon q) (factorPC ident (kon x))).right.1

theorem step_bound (v : 0 < q) (x k : N M) : step q x k < q := offI v _

theorem step_zero (v : 0 < q) (x : N M) : step q x 0 = 0 := by rw [step,times0,off_id v]

theorem step_one (h : x < q) : step q x 1 = x := by rw [step,times_comm,times_one,off_id h]

theorem step_full (v : 0 < q) (x : N M) : step q x q = 0 := by
  rw [step,times_comm,off_multiple v]

theorem step_add (v : 0 < q) (x i j : N M) :
    step q x (plus i j) = cyc q (step q x i) (step q x j) := by
  rw [←off_plus (step_bound v _ _) (step_bound v _ _)]
  unfold step
  rw [times_comm _ x,times_add,times_comm x i,times_comm x j,off_add v,
    comm (times i x) (Letter.offset _ _),off_add v,comm (times i x)]

theorem step_next (h : x < q) (i : N M) :
    step q x (S i) = cyc q (step q x i) x := by
  rw [←plus_one,step_add (llt (zle _) h),step_one h]

theorem step_mult (v : 0 < q) (g : step q x k = 0) (i : N M) : step q x (times i k) = 0 := by
  apply D.ind (r:=fun j => step q x (times j k) = 0) _ _ _ i
  · exact ((FnV.fixed (step_inside q x)).call
      (timesD (Num.norm (V.root M)) (Num.const k))).eq (Num.const _)
  · rw [times0,step_zero v]
  intro j a
  rw [timesS,step_add v,g,cyc_zero (step_bound v _ _),a]

end Edge.Rigid
