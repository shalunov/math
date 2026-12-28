import UpperRankNonordinalSeeds
import RelayActualFactorCollapseNative

set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb

variable {M : ZFCModel.{0}} {κ H N j a w G : M.obj}

private def CoordRead (M : ZFCModel.{0}) (X D i f : M.obj) :=
  ∀ z, M.mem z X → ∀ x, M.mem x X → M.mem z D →
    graphIn M X z i x → graphIn M X f z x

private theorem coord_read_adm (M : ZFCModel.{0}) :
    Adm M (fun X s => CoordRead M X (s 0) (s 1) (s 2)) := by
  have a := graphIn_adm M 3 1 4 (by decide) (by decide) (by decide)
  have b := graphIn_adm M 2 3 4 (by decide) (by decide) (by decide)
  refine ((((Emb.member M 3 0).imp (a.imp b)).all 4).all 3).congr ?_
  intro X s
  simp (disch := decide) only [CoordRead,Function.update_self,Function.update_of_ne]

private def ConstantRead (M : ZFCModel.{0}) (X D x f : M.obj) :=
  ∀ z, M.mem z X → M.mem z D → graphIn M X f z x

private theorem constant_read_adm (M : ZFCModel.{0}) :
    Adm M (fun X s => ConstantRead M X (s 0) (s 1) (s 2)) := by
  have b := graphIn_adm M 2 3 1 (by decide) (by decide) (by decide)
  refine (((Emb.member M 3 0).imp b).all 3).congr ?_
  intro X s
  simp (disch := decide) only [ConstantRead,Function.update_self,Function.update_of_ne]

/-- Constant model-coded maps have the actual chosen value even when
their domain is an arbitrary internal set. -/
private theorem constant_map {I A x : M.obj} (hx : M.mem x A) :
    ∃ z, M.Map z I A ∧ ∀ i, M.mem i I → M.atPair z i x := by
  obtain ⟨_,r⟩ := M.relate I A (M.env x) (fun s => s 1 = s 2) (by sets16410)
  change M.Rel I A _ (fun _ y => y = x) at r
  obtain ⟨z,m,out⟩ := select r (fun _ _ => ⟨x,hx,rfl⟩)
  exact ⟨z,m,fun i hi => out _ hi ▸ (m.2 _ hi).2⟩

variable (h : Inaccessible M κ) (v : levels M κ H)
include h v

/-- The finite nonordinal factor image genuinely includes all old low
elements and every image of an original source-level element. The first
inclusion uses the actual coordinate map on a one-element supported
seed, the second the actual constant function. -/
theorem actual_nonordinal_factor_captures
    (el : Elementary M (M.app H κ) N j) (tn : M.isTrans N)
    (aκ : M.mem a κ) (wa : M.mem w a) (ωw : M.mem M.omega w)
    (gm : M.Map G M.omega (M.app H κ))
    (stock : ∀ n, M.mem n M.omega → ∀ d, M.mem d (M.app G n) ↔ M.Map d n (M.app H a))
    (covered : ∀ n z, M.mem n M.omega → M.Map z n (M.app H w) →
      M.mem z N ∧ M.mem z (M.app j (M.app G n)))
    (fixedEmpty : M.app j M.empty = M.empty) :
    (∀ x, M.mem x (M.app H w) → FiniteFactorValue M j G (M.app H w) (M.app H a) x) ∧
    ∀ x, M.mem x (M.app H a) → FiniteFactorValue M j G (M.app H w) (M.app H a) (M.app j x) := by
  let X := M.app H κ
  let A := M.app H a
  let W := M.app H w
  let n := M.succ M.empty
  let D := M.app G n
  have tx := v.trans h.1.1 (at_top _ _)
  have xr : M.mem A X := (v.2 _ (at_top _ _) _).mpr ⟨_,aκ,fun _ t => t⟩
  have wκ := h.1.1.1 _ aκ _ wa
  have eω := M.laws.infinity.1.1
  have eX := v.ordinals h.1.1 (at_top _ _) _ (h.1.1.1 _ h.2.1 _ eω)
  have eW : M.mem M.empty W :=
    v.ordinals h.1.1 (below_top wκ) _ ((ord_mem h.1.1 wκ).1 _ ωw _ eω)
  have nn := M.laws.infinity.1.2 _ eω
  have i0 : M.mem M.empty n := at_top _ _
  have dx : M.mem D X := (gm.2 _ nn).1
  have dstock : ∀ f, M.mem f D ↔ M.Map f n A := stock _ nn
  have cvalue (x : M.obj) (hx : M.mem x W) :
      ∃ z, M.Map z n W ∧ M.mem z N ∧ M.mem z (M.app j D) ∧ M.atPair z M.empty x := by
    obtain ⟨z,zm,zc⟩ := constant_map (I := n) hx
    exact ⟨z,zm,(covered _ _ nn zm).1,(covered _ _ nn zm).2,zc _ i0⟩
  constructor
  · intro x hx
    obtain ⟨z,zm,zN,zD,zx⟩ := cvalue _ hx
    obtain ⟨_,r⟩ := M.relate D A (M.env M.empty) (fun s => M.atPair (s 0) (s 2) (s 1)) (by sets16410)
    change M.Rel D A _ (fun u y => M.atPair u M.empty y) at r
    obtain ⟨f,fm,ev⟩ := select r (fun u ud => by
      have um := (dstock _).mp ud
      exact ⟨_,(um.2 _ i0).1,(um.2 _ i0).2⟩)
    have fx := rank_map_mem h v dx xr fm
    have source : CoordRead M X D M.empty f := by
      intro s sx y yx sd p
      have sy := (graphIn_iff tx sx eX yx).mp p
      have read := (map_at ((dstock _).mp sd) (ev _ sd)).symm.trans
        (map_at ((dstock _).mp sd) sy)
      exact (graphIn_iff tx fx sx yx).mpr (read ▸ (fm.2 _ sd).2)
    have target := (el.transfer3 (coord_read_adm M) dx eX fx).mp source
    have realx : M.mem x N := Emb.edge_mem tn zN zx
    have eN := (el.1.2 _ eX).1
    have zedge : M.atPair z (M.app j M.empty) x := fixedEmpty.symm ▸ zx
    have read := target _ zN _ realx zD ((graphIn_iff tn zN eN realx).mpr zedge)
    exact ⟨n,z,f,nn,zm,fm,(graphIn_iff tn (el.1.2 _ fx).1 zN realx).mp read⟩
  · intro x hx
    obtain ⟨z,zm,zN,zD,_⟩ := cvalue _ eW
    obtain ⟨f,fm,ev⟩ := constant_map (I := D) hx
    have fx := rank_map_mem h v dx xr fm
    have xX := tx _ xr _ hx
    have source : ConstantRead M X D x f := fun s sx sd =>
      (graphIn_iff tx fx sx xX).mpr (ev _ sd)
    have target := (el.transfer3 (constant_read_adm M) dx xX fx).mp source
    exact ⟨n,z,f,nn,zm,fm,(graphIn_iff tn (el.1.2 _ fx).1 zN (el.1.2 _ xX).1).mp
      (target _ zN zD)⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
