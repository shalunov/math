import IU13BMountProjectionCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}

theorem normal_adm (M : ZFCModel.{0}) :
    Adm M (fun X s => NormalAt M X (s 4) (s 5) (s 6) (s 7)) := by
  have s := graphIn_adm_wide M 16 6 8 9 (by decide) (by decide) (by decide)
  have t := graphIn_adm_wide M 16 6 10 11 (by decide) (by decide) (by decide)
  have u := graphIn_adm_wide M 16 7 10 11 (by decide) (by decide) (by decide)
  have edge (i : Nat) := graphIn_adm_wide M (i+2) i 0 1 (by omega) (by omega) (by omega)
  have inv (i : Nat) := graphIn_adm_wide M (i+2) i 1 0 (by omega) (by omega) (by omega)
  have ord (k i : Nat) := ((member M 0 k).imp (((member M 1 k).imp
    ((edge i).iff (member M 0 1))).all 1)).all 0
  have sw (k i j : Nat) := ((member M 0 k).imp (((member M 1 k).imp
    ((edge j).iff (inv i))).all 1)).all 0
  have pr (k i j : Nat) (hj : 3 < j) := ((member M 0 k).imp (((member M 1 k).imp
    ((edge i).iff (((member M 2 0).and (three_adm M j hj)).some 2))).all 1)).all 0
  have a := (ord 4 8).imp (ord 5 9)
  have b := ((t.and ((sw 4 8 10).and (sw 5 9 11))).some 11).some 10
  have c := ((u.imp ((pr 4 8 10 (by decide)).imp (pr 5 9 11 (by decide)))).all 11).all 10
  exact ((s.imp (a.and (b.and c))).all 9).all 8

theorem OrderProjection.image (c : OrderProjection M κ ρ F H) (y : FiniteCore M Y)
    (e : Elementary M Y X σ) (tx : M.isTrans X)
    (ky : M.mem κ Y) (ry : M.mem ρ Y) (fy : M.mem F Y) (hy : M.mem H Y) :
    OrderProjection M (M.app σ κ) (M.app σ ρ) (M.app σ F) (M.app σ H) := by
  let v := fun i : Nat => if i = 4 then κ else if i = 5 then ρ else F
  have mem i (_ : i < 7) : M.mem (v i) Y := by
    unfold v
    split
    · exact ky
    split
    · exact ry
    exact fy
  have q : NormalAt M Y κ ρ F H ↔
      NormalAt M X (M.app σ κ) (M.app σ ρ) (M.app σ F) (M.app σ H) :=
    elementary_transfer_parameters e (normal_adm M) 7 v hy mem
  exact (normal_iff (y.up e tx) (e.1.2 _ ky).1 (e.1.2 _ ry).1 (e.1.2 _ fy).1 (e.1.2 _ hy).1
    (trans_under e tx ky c.small) (trans_under e tx ry c.big)).mp
      (q.mp ((normal_iff y ky ry fy hy c.small c.big).mpr c))
end IU13B1.Neeman
