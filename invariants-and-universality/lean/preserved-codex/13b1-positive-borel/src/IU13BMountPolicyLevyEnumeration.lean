import IU13BMountPolicyNice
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

open IU16410.CohenRealization
variable {ρ : M.obj} {𝒢 : Set M.obj}

theorem collapse_offers (g : Generic (levyOrder M δ) 𝒢) (ne : ∃ a, M.mem a δ)
    (m : M.Map ρ δ W) (onto : M.Onto ρ δ W) :
    let P := levyPresentation M δ
    let E := extension P g
    let e := checkInclusion P g
    let Q := E.sUnion (filterObj P g)
    ∃ F, E.Map F E.omega (e.j W) ∧ E.Onto F E.omega (e.j W) ∧
      (∀ i, E.mem i E.omega → E.app F i = E.app (e.j ρ) (E.app Q i)) ∧
      ∀ p ∈ 𝒢, ∀ i a, M.atPair p i a → E.app F (e.j i) = e.j (M.app ρ a) := by
  intro P E e Q
  obtain ⟨qm,qs⟩ := levy_generic_union_surjects g ne
  change E.Map Q E.omega (e.j δ) at qm
  have lm := lift_map e m
  obtain ⟨F,fm,t⟩ := gstar_history_track qm lm
  refine ⟨F,fm,?_,t,?_⟩
  · intro b bw
    obtain ⟨b,bm,rfl⟩ := (e.members _ _).mp bw
    obtain ⟨j,jd,rfl⟩ := onto b bm
    obtain ⟨i,iw,qp⟩ := qs _ ((e.mem _ _).mpr jd)
    refine ⟨i,iw,?_⟩
    have e₀ : E.app Q i = e.j j := map_at qm qp
    rw [t _ iw,e₀,lift_app e m jd]
  intro p pg i a pa
  obtain ⟨n,nw,pm⟩ := g.valid _ pg
  obtain ⟨iw,ad⟩ := pair_domain pm.map pa
  have iw' : E.mem (e.j i) E.omega := e.natural ▸ (e.mem _ _).mpr (M.omega_ord.1 _ nw _ iw)
  have qp : E.atPair Q (e.j i) (e.j a) := by
    change E.mem (E.ordered (e.j i) (e.j a)) (E.sUnion (filterObj P g))
    rw [←e.ordered]
    exact (E.laws.union_spec _ _).mpr ⟨e.j p,((extension_spec P g).2.2.1 _).mpr
      ⟨p,pg,rfl⟩,(e.mem _ _).mpr pa⟩
  rw [t _ iw',map_at qm qp,lift_app e m ad]

end Policies
end Arena
end IU13B1.Neeman
