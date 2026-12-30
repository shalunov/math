import IU13BMountPolicyDense
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000
open IU16410.CohenRealization IU13B1.RankClock
variable {ρ D₀ ξ θ η : M.obj} {𝒢 : Set M.obj}
variable (inc : Inaccessible M δ) (lev : levels M δ W) (mρ : M.Map ρ δ (M.app W δ))
include inc lev mρ

theorem all_offers (onto : M.Onto ρ δ (M.app W δ)) (g : Generic (levyOrder M δ) 𝒢) :
    let P := levyPresentation M δ
    let E := extension P g
    let e := checkInclusion P g
    let Q := E.sUnion (filterObj P g)
    ∃ F, E.Map F E.omega (e.j (M.app W δ)) ∧ E.Onto F E.omega (e.j (M.app W δ)) ∧
      (∀ i, E.mem i E.omega → E.app F i = E.app (e.j ρ) (E.app Q i)) ∧
      ∀ D, Rich M δ W D → ∀ ξ, E.mem ξ E.omega →
        ∃ i k, E.mem i E.omega ∧ E.mem ξ i ∧ M.mem k δ ∧ E.atPair (e.j D) (e.j k) (E.app F i) ∧
          ∀ j, E.mem j i → E.mem (E.app F j) (e.j (M.app W k)) := by
  intro P E e Q
  obtain ⟨F,fm,fs,r,read⟩ := collapse_offers g ⟨_,inc.2.1⟩ mρ onto
  refine ⟨F,fm,fs,r,?_⟩
  intro D rich ξ xw
  rw [←e.natural] at xw
  obtain ⟨z,zw,rfl⟩ := (e.members _ _).mp xw
  obtain ⟨_,ds,dense⟩ := dense_offers inc lev mρ onto rich zw
  obtain ⟨p,pg,pd⟩ := g.meets dense
  obtain ⟨i,k,y,a,u,iw,zi,kd,wu,ky,ip,ay,t⟩ := ((ds _).mp pd).2
  obtain ⟨_,table⟩ := lev.1
  refine ⟨e.j i,k,e.natural ▸ (e.mem _ _).mpr iw,(e.mem _ _).mpr zi,kd,?_,?_⟩
  · rw [read _ pg _ _ ip,map_at mρ ay]
    exact (e.graph _ _ _).mpr ky
  intro j ji
  obtain ⟨j₀,lt,rfl⟩ := (e.members _ _).mp ji
  obtain ⟨d,x,pd,dx,xu⟩ := t _ lt
  rw [read _ pg _ _ pd,map_at mρ dx,map_at table wu]
  exact (e.mem _ _).mpr xu

end Policies
end Arena
end IU13B1.Neeman
