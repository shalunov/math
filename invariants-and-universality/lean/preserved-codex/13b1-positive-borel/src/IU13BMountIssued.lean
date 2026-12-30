import IU13BMountImage
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}

variable {κ Λ ρ σ Q L Z W U B : M.obj}

def PowerMap (M : ZFCModel.{0}) (Y A B E : M.obj) :=
  ∃ U V, PowAt M Y A U ∧ PowAt M Y B V ∧ M.Map E U V

theorem PowAt.inside (h : Stocks M Y) (a : M.mem A Y)
    (u : PowAt M Y A U) : M.mem U Y := by
  obtain ⟨W,w,r⟩ := h.internal_power a
  exact (M.laws.ext W U (fun i => (r i).trans (u i).symm)) ▸ w

theorem PowerMap.image (h : PowerMap M Y A B E) (y : Stocks M Y)
    (e : Elementary M Y X σ) (t : M.isTrans X)
    (ay : M.mem A Y) (by' : M.mem B Y) (ey : M.mem E Y) :
    PowerMap M X (M.app σ A) (M.app σ B) (M.app σ E) := by
  obtain ⟨U,V,u,v,r⟩ := h
  have a := u.inside y ay
  have b := v.inside y by'
  exact ⟨_,_,u.image e y.trans t ay a,v.image e y.trans t by' b,
    RankSets.elementary_literal_map_image e y.trans t a b ey r⟩

def Issued (M : ZFCModel.{0}) (Y κ ρ E F : M.obj) :=
  PowerMap M Y κ ρ E ∧ ∃ I J, M.Product κ κ I ∧ M.Product ρ ρ J ∧ PowerMap M Y I J F

theorem Local.square_mem (h : Local M Y) (ky : M.mem κ Y) (p : M.Product κ κ I) :
    M.mem I Y := by
  obtain ⟨U,u,r⟩ := h.square ky
  exact (M.laws.ext U I (fun i => (r i).trans (p i).symm)) ▸ u

theorem Issued.image (r : Issued M Y κ ρ E F) (y : Local M Y)
    (e : Elementary M Y X σ) (t : M.isTrans X)
    (ky : M.mem κ Y) (ry : M.mem ρ Y) (ey : M.mem E Y) (fy : M.mem F Y) :
    Issued M X (M.app σ κ) (M.app σ ρ) (M.app σ E) (M.app σ F) := by
  obtain ⟨a,I,J,i,j,z⟩ := r
  have u := y.square_mem ky i
  have v := y.square_mem ry j
  have h := y.toFiniteCore.up e t
  exact ⟨a.image y.toStocks e t ky ry ey,_,_,square_image i e y.trans h ky u,
    square_image j e y.trans h ry v,z.image y.toStocks e t u v fy⟩

theorem Issued.stocks (r : Issued M X κ Λ E F) : TwoStocks M X κ Λ E F := by
  obtain ⟨⟨U,V,u,_,m⟩,I,J,i,j,W,Z,w,z,p⟩ := r
  refine ⟨⟨_,_,m,u⟩,W,Z,p,fun d => (w _).trans (and_congr_right fun _ => ?_),?_⟩
  · exact ⟨fun a y h => (i _).mp (a _ h),fun a y h => (i _).mpr (a _ h)⟩
  exact fun _ b _ a => (j _).mp (((z _).mp b).2 _ a)
end IU13B1.Neeman
