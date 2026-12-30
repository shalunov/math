import IU13BMountReindex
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
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}

namespace Plane
variable (p₀ : Plane M Q κ Λ E F H T R P G)
include p₀

theorem common_label (dec : Decoder M Q κ Λ E F l r) (ar : M.mem a Λ) :
    ∀ n, M.mem n M.omega → ∀ s, M.Map s n P → ∃ c, M.mem c Λ ∧ CommonLabel M Q κ G s c := by
  refine M.induct (push P (push Λ (push Q (push κ (M.env G))))) (fun v =>
    ∀ s, M.Map s (v 0) (v 1) → ∃ c, M.mem c (v 2) ∧ CommonLabel M (v 3) (v 4) (v 5) s c)
    (by unfold CommonLabel; sets16410) ?_ ?_
  · intro s m
    exact ⟨a,ar,fun j _ h => (M.laws.empty_spec j (pair_domain m h).1).elim⟩
  intro n _ ih s m
  change M.Map s (M.succ n) P at m
  obtain ⟨t,mt,ts⟩ := IU13B.ModelBT.Wadge.restrict_map m (c := n) (fun _ l => below_top l)
  obtain ⟨b,bl,k⟩ := ih t mt
  obtain ⟨f,w,fq,mf,wl,evf⟩ := p₀.total_term (m.2 _ (at_top _ _)).1
  obtain ⟨c,U,V,cl,u,v,cb,cw⟩ := dec.cover _ _ bl wl
  refine ⟨c,cl,?_⟩
  intro j x h
  rcases (M.mem_succ _ _).mp (pair_domain m h).1 with jn|rfl
  · have jt := (mt.2 _ jn).2
    have ex := (map_at m (ts _ jt)).symm.trans (map_at m h)
    obtain ⟨g,gq,mg,_,rfl,r⟩ := k _ _ jt
    obtain ⟨g',gq',mg',e,_⟩ := p₀.reindex dec.left dec.fst u cb cl bl gq mg
    have hit := (e.trans (map_at p₀.map r)).trans ex
    exact ⟨_,gq',mg',_,rfl,hit ▸ (p₀.map.2 _ ((p₀.total gq' mg' cl).stock p₀.terms)).2⟩
  obtain ⟨g,gq,mg,e,_⟩ := p₀.reindex dec.right dec.snd v cw cl wl fq mf
  have hit := (e.trans evf).trans (map_at m h)
  exact ⟨_,gq,mg,_,rfl,hit ▸ (p₀.map.2 _ ((p₀.total gq mg cl).stock p₀.terms)).2⟩
end Plane
end IU13B1.Neeman
