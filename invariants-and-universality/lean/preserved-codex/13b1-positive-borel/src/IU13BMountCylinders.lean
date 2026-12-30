import IU13BMountLayer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}

theorem layer_adm (M : ZFCModel.{0}) :
    Adm M (fun X s => LayerAt M X (s 16) (s 12) (s 13) (s 14) (s 15)) := by
  have a := graphIn_adm_wide M 24 15 8 9 (by decide) (by decide) (by decide)
  have o := ordered_test M 8 3 4 (by decide) (by decide) (by decide)
  have r := (o.and a).some 8
  have s := ((member M 0 6).iff ((member M 0 5).or (equal M 0 5))).all 0
  have t := ((member M 0 3).iff ((member M 0 6).or (equal M 0 6))).all 0
  have b := ((member M 5 16).and ((s.and t).some 6)).some 5
  have p := adm_map_high M 3 12 17 (by decide) (by decide) (by decide)
  have q := adm_map_high M 3 13 17 (by decide) (by decide) (by decide)
  have l := ((member M 17 4).iff p).all 17
  have u := ((member M 17 9).iff q).all 17
  have base := ((member M 3 16).imp (b.neg.imp (((r.and (l.and u)).some 9).some 4))).all 3
  have c := graphIn_adm_wide M 24 17 6 18 (by decide) (by decide) (by decide)
  have d := graphIn_adm_wide M 24 17 5 19 (by decide) (by decide) (by decide)
  have f := graphIn_adm_wide M 24 10 18 19 (by decide) (by decide) (by decide)
  have g := graphIn_adm_wide M 24 11 18 19 (by decide) (by decide) (by decide)
  have v := graphIn_adm_wide M 24 14 10 11 (by decide) (by decide) (by decide)
  have i := ((member M 17 4).iff (p.and (((c.and (d.and f)).some 19).some 18))).all 17
  have j := ((member M 17 9).iff (q.and (((c.and (d.and g)).some 19).some 18))).all 17
  have z := ((r.and (i.and j)).some 9).some 4
  have e := (s.and ((t.and z).some 3)).some 6
  exact base.and (((member M 5 16).imp (((v.imp e).all 11).all 10)).all 5)

theorem Cylinders.image (c : Cylinders M κ ρ F K) (y : FiniteCore M Y)
    (e : Elementary M Y X σ) (tx : M.isTrans X)
    (ky : M.mem κ Y) (ry : M.mem ρ Y) (fy : M.mem F Y) (ty : M.mem K Y) :
    Cylinders M (M.app σ κ) (M.app σ ρ) (M.app σ F) (M.app σ K) := by
  let a := fun i : Nat => if i = 12 then κ else if i = 13 then ρ else if i = 14 then F else K
  have mem i (_ : i < 16) : M.mem (a i) Y := by
    unfold a
    split
    · exact ky
    split
    · exact ry
    split
    · exact fy
    exact ty
  have q : LayerAt M Y M.omega κ ρ F K ↔
      LayerAt M X (M.app σ M.omega) (M.app σ κ) (M.app σ ρ) (M.app σ F) (M.app σ K) :=
    elementary_transfer_parameters e (layer_adm M) 16 a y.nat mem
  rw [image_omega e y.trans tx y.nat] at q
  exact (layer_iff (y.up e tx) (e.1.2 _ ky).1 (e.1.2 _ ry).1 (e.1.2 _ fy).1 (e.1.2 _ ty).1).mp
    (q.mp ((layer_iff y ky ry fy ty).mpr c))
end IU13B1.Neeman
