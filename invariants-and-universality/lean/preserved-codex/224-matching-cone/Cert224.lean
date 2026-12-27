import Checks224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
open IU823FO.Machine
variable {x y W r₀ : Real M} {o g h p q : Fn M} {j : M.obj} {m n w i : N M}
variable {F P : M.obj} {l k : N M}

variable {v t : N M}

theorem stretchC (c : Computes o g) (d : Computes o h) :
    Computes o fun i => stretch (g i) (h i) :=
  Computes.loop (s:=fun _ _ x => ev x) d c
    (Computes.ident.right.right.add Computes.ident.right.right)

theorem cylinderC (c : Computes o g) (d : Computes o h) :
    Computes o fun i => Cyl (unword (g i)) (h i) := by
  apply Computes.tab (r:=fun i => bit (unword (g i))) d
  apply (((c.ap Computes.ident.left).look Computes.ident.right).bool).cong
  intro i
  exact ((show Inside (fun j => look (g (lo i)) j) from
    graph_exists (by fw)).bit_tape (hi i)).symm

theorem dictionary (W : Real M) (m : N M) :
    ∃ t : N M, ∀ r : Real M, look t (Cyl r m) = 0 ↔ ¬ stage W 0 m r := by
  obtain ⟨b,u⟩ := (level_count m).bounded
  let p := fun w => if stage W 0 m (unword w) then (1 : N M) else 0
  have a : Inside p := graph_exists (Num.cond
    (stageR W 0 m (unwordD (Num.norm (V.root M)))) (Num.const _) (Num.const _))
  refine ⟨tab b p,fun r => ?_⟩
  rw [look_tab a (u _ ⟨r,rfl⟩)]
  have e := agreeCyl (unword_cyl (Cyl r m))
  unfold p
  split
  next h => exact ⟨fun a => (nz a).elim,fun a =>
    (a (stageL W 0 m _ _ (fun i l => (e i l).symm) h)).elim⟩
  next h => exact ⟨fun _ t => h (stageL W 0 m _ _ e t),fun _ => rfl⟩

theorem check_vote {a b c d : Fn M}
    (cg : Computes o g) (ci : Computes o a) (cv : Computes o b)
    (cn : Computes o c) (cw : Computes o d) (W : Real M) (m : N M) :
    Checks o (fun z => Vote W m g (a z) (b z) (c z) (unword (d z))) := by
  obtain ⟨t,u⟩ := dictionary W m
  apply Checks.and
  · exact (checks_eq ((Computes.kon t).look (cylinderC cw (Computes.kon m)))
      (Computes.kon 0)).congr fun _ => u _
  exact checks_eq (cg.ap ((cylinderC cw cn).pair ci)) cv.succ

def wordAtIndex (n t j : N M) := Cyl (unword (look t j)) n

def Certificate (W : Real M) (m k : N M) (g : Fn M) (i v n t : N M) :=
  m ≤ n ∧ pow n < stretch (lo t) k ∧ ∀ j, j < lo t →
    Vote W m g i v n (unword (look t j)) ∧
    ∀ l, l < j → wordAtIndex n t j ≠ wordAtIndex n t l

theorem cert_check (W : Real M) (m k : N M) (cg : Computes o g) :
    Checks o fun z => Certificate W m k g (lo z) (lo (hi z)) (lo (hi (hi z))) (hi (hi (hi z))) := by
  let v := Computes.ident (o:=o)
  let n := v.right.right.left
  let t := v.right.right.right
  apply Checks.and (checks_le (Computes.kon m) n)
  apply Checks.and (checks_lt (stretchC (Computes.kon 1) n)
    (stretchC t.left (Computes.kon k)))
  apply checks_all t.left
  apply Checks.and (check_vote cg v.left.left v.left.right.left
    (n.ap v.left) ((t.ap v.left).look v.right) W m)
  apply checks_all v.right
  let c := t.ap v.left.left
  let a := n.ap v.left.left
  exact (checks_eq (cylinderC (c.look v.left.right) a) (cylinderC (c.look v.right) a)).neg

end Joined224
