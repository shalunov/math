import IU13BMountShiftIso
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

theorem RegularCut.partial_graph (c : RegularCut M Y θ J L)
    (p : Local M Y) (w : M.mem M.omega θ) (kl : M.mem κ L)
    (small : NoCofinalMap M Y κ θ) (fy : M.mem f Y) (h : PartialFunctionOn M κ L f D) :
    M.mem f L := by
  have k := p.trans _ c.inner _ kl
  obtain ⟨i,it,A,a,z⟩ := c.partial_bound (G := f) w small p k fy
    (fun _ _ e => ⟨h.1 _ (pair_domain h.2.map e).1,(pair_domain h.2.map e).2,map_at h.2.map e⟩)
  have q := c.relative_local p w
  have al := (c.hist.below (at_top _ _) c.top it a).1
  obtain ⟨U,ul,v,t⟩ := c.hist.bounds c.top c.lim _ (q.pair kl al)
  have ku := t _ v κ ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  have au := t _ v A ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨I,il,r⟩ := q.square ul
  apply c.downward fy il
  intro x xf
  obtain ⟨j,jd,rfl⟩ := h.2.map.1 _ xf
  exact (r _).mpr ⟨_,_,t _ ku _ (h.1 _ jd),t _ au _ (z _ _ (h.2.map.2 _ jd).2),rfl⟩

theorem OnTerms.elementary_from_range (p : OnTerms M Z N P ρ π σ G₀ G j)
    (r : RangeOf M j N W) (w : Witnesses M P W) :
    Elementary M N P j :=
  elementary_from_witnesses p.map p.inj p.membership r w
end IU13B1.Neeman
