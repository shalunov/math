import RelayInternalMostowskiNative
import RelaySeedIntrinsicExtensionalNative
import RelayDerivedSeedIntrinsicMountNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

/-- Literal transitive target of the intrinsic bounded scalar ultrapower.
Inputs are only the same model's complete filter and full function
stock. No elementary target embedding or target rank is supplied. -/
theorem intrinsic_bounded_seed_transitive {D F H A : V.obj}
    (uf : SeedUltra V D F) (complete : SeedOmegaIntersection V D F)
    (stock : ∀ f, V.mem f H ↔ V.Map f D A)
    (tr : V.isTrans A) (nonempty : ∃ a, V.mem a A) :
    ∃ T v, V.Map v H T ∧ V.Onto v H T ∧ V.isTrans T ∧
      ∀ f g, V.mem f H → V.mem g H →
      (V.app v f = V.app v g ↔ modSeed V D F f g true) ∧
      (V.mem (V.app v f) (V.app v g) ↔ modSeed V D F f g false) := by
  have st f (h : V.mem f H) := (stock _).mp h
  obtain ⟨U,q,μ,qm,onto,eq,rel⟩ := intrinsic_bounded_seed_quotient uf.toSeedFilter st
  have wf := intrinsic_quotient_wf_of_complete complete st qm onto rel
  have ext := intrinsic_bounded_seed_extensional uf stock tr nonempty qm onto eq rel
  obtain ⟨T,c,cm,co,ci,ct,read⟩ := actual_internal_mostowski wf ext
  obtain ⟨B,b⟩ := V.cartesian H T
  obtain ⟨v,vm,_,vc⟩ := internal_compose_graph qm cm b
  have val f (fh : V.mem f H) : V.app v f = V.app c (V.app q f) :=
    map_at vm ((vc _ _).mpr ⟨_,(qm.2 _ fh).2,(cm.2 _ (qm.2 _ fh).1).2⟩)
  refine ⟨T,v,vm,?_,ct,?_⟩
  · intro x xt
    obtain ⟨u,uu,ux⟩ := co _ xt
    obtain ⟨f,fh,fu⟩ := onto _ uu
    exact ⟨f,fh,(val _ fh).trans ((congrArg (V.app c) fu).trans ux)⟩
  · intro f g fh gh
    rw [val _ fh,val _ gh]
    exact ⟨(Iff.intro (ci _ _ (qm.2 _ fh).1 (qm.2 _ gh).1) (congrArg (V.app c))).trans
      (eq _ _ fh gh),(read _ _ (qm.2 _ fh).1 (qm.2 _ gh).1).trans (rel _ _ fh gh)⟩

theorem bounded_derived_seed_transitive {κ H Y j D z A W : V.obj}
    (h : Inaccessible V κ) (v : levels V κ H)
    (e : Elementary V (V.app H κ) Y j) (yn : V.isTrans Y)
    (d : V.mem D (V.app H κ)) (seed : V.mem z (V.app j D))
    (fixW : V.app j V.omega = V.omega)
    (fix : ∀ n, V.mem n V.omega → V.app j n = n)
    (stock : ∀ f, V.mem f W ↔ V.Map f D A) (tr : V.isTrans A)
    (nonempty : ∃ a, V.mem a A) :
    ∃ F T c, SeedSection V j D z F ∧ SeedUltra V D F ∧ SeedOmegaIntersection V D F ∧
      V.Map c W T ∧ V.Onto c W T ∧ V.isTrans T ∧
      ∀ f g, V.mem f W → V.mem g W →
      (V.app c f = V.app c g ↔ modSeed V D F f g true) ∧
      (V.mem (V.app c f) (V.app c g) ↔ modSeed V D F f g false) := by
  obtain ⟨F,uf,whole,proper,up,meet,comp⟩ :=
    derived_seed_finite e (v.trans h.1.1 (at_top _ _)) yn (rank_power_mem h v d) seed
  have ul : SeedUltra V D F := ⟨⟨whole,proper,up,meet⟩,comp⟩
  have cc := RankSets.actual_rank_derived_seed_complete h v rfl e yn d seed uf fixW fix
  obtain ⟨T,c,qm,on,ct,read⟩ := intrinsic_bounded_seed_transitive ul cc stock tr nonempty
  exact ⟨F,T,c,uf,ul,cc,qm,on,ct,read⟩

end IU13B2.Dyadic.InternalTree.Loom
