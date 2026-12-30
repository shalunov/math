import IU13BMountNearDuoSheetReaderRankTables
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}
variable {κ : M.obj}
variable (core : FiniteCore M Y) (rise : Elementary M Y X σ) (tx : M.isTrans X)
variable (ky : M.mem κ Y) (ry : M.mem ρ Y) (ey : M.mem E Y) (fy : M.mem F Y)
variable (hy : M.mem H Y) (bookY : M.mem K Y) (dy : M.mem D Y)

include rise tx in
theorem map_down (ty : M.isTrans Y) (ay : M.mem A Y) (by' : M.mem B Y) (gy : M.mem g Y)
    (map : M.Map (M.app σ g) (M.app σ A) (M.app σ B)) : M.Map g A B := by
  let row : Nat → M.obj := push g (push A (fun _ => B))
  have ok : ∀ i, M.mem (row i) Y := push_read gy (push_read ay (fun _ => by'))
  exact (transport_local (ciMap 0 1 2) rise ty tx 2 row by' (fun i _ => ok i)).mpr map

include rise tx in
theorem power_down (loc : Stocks M Y) (ay : M.mem A Y) (by' : M.mem B Y) (gy : M.mem g Y)
    (r₀ : PowerMap M X (M.app σ A) (M.app σ B) (M.app σ g)) : PowerMap M Y A B g := by
  obtain ⟨U,uy,u⟩ := loc.internal_power ay
  obtain ⟨V,vy,v⟩ := loc.internal_power by'
  obtain ⟨U',V',u',v',m⟩ := r₀
  have eu := u.image rise loc.trans tx ay uy
  have ev := v.image rise loc.trans tx by' vy
  have eq := M.laws.ext U' _ (fun i => (u' i).trans (eu i).symm)
  have eq' := M.laws.ext V' _ (fun i => (v' i).trans (ev i).symm)
  rw [eq,eq'] at m
  exact ⟨U,V,u,v,map_down rise tx loc.trans uy vy gy m⟩

include rise tx ky ry ey fy in
theorem issued_down (loc : Local M Y)
    (src : IU13B1.Neeman.Issued M X (M.app σ κ) (M.app σ ρ) (M.app σ E) (M.app σ F)) :
    IU13B1.Neeman.Issued M Y κ ρ E F := by
  obtain ⟨I,iy,s⟩ := loc.square ky
  obtain ⟨J,jy,t'⟩ := loc.square ry
  obtain ⟨u,I',J',s',t'',m⟩ := src
  have h := loc.toFiniteCore.up rise tx
  have a := square_image s rise loc.trans h ky iy
  have b' := square_image t' rise loc.trans h ry jy
  rw [M.laws.ext I' _ (fun i => (s' i).trans (a i).symm),
      M.laws.ext J' _ (fun i => (t'' i).trans (b' i).symm)] at m
  exact ⟨power_down rise tx loc.toStocks ky ry ey u,I,J,s,t',
    power_down rise tx loc.toStocks iy jy fy m⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


