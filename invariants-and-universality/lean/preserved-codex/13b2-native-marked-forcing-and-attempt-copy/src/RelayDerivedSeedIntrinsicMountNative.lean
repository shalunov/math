import RelayDerivedSeedOmegaCompleteNative
import UpperRankFormula

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets

variable {M : ZFCModel.{0}}

/-- A real fixed-omega derived seed over a rank-initial inaccessible
source has the full represented countable intersection property.
No closure of the source under families is assumed: the actual
powerset and map rank bounds prove it. -/
theorem actual_rank_derived_seed_complete {κ H X Y j D z F : M.obj}
    (h : Inaccessible M κ) (v : levels M κ H)
    (sx : X = M.app H κ)
    (e : Elementary M X Y j) (yn : M.isTrans Y)
    (d : M.mem D X) (seed : M.mem z (M.app j D)) (uf : SeedSection M j D z F)
    (fixW : M.app j M.omega = M.omega)
    (fix : ∀ n, M.mem n M.omega → M.app j n = n) :
    SeedOmegaIntersection M D F := by
  subst X
  have dx := rank_power_mem h v d
  have ff : M.mem F (M.app H κ) := rank_subset_mem v dx (fun A af =>
    (M.laws.power_spec _ _).mpr ((uf _).mp af).1)
  have wx := rank_omega_mem h v
  exact derived_seed_omega_intersection e (v.trans h.1.1 (at_top _ _)) yn wx d seed uf fixW fix
    (fun _ sm => rank_map_mem h v wx ff sm)

theorem bounded_derived_section_realizes_intrinsic_quotient
    {κ H Y j D z A W : M.obj}
    (h : Inaccessible M κ) (v : levels M κ H)
    (e : Elementary M (M.app H κ) Y j) (yn : M.isTrans Y)
    (d : M.mem D (M.app H κ)) (seed : M.mem z (M.app j D))
    (fixW : M.app j M.omega = M.omega)
    (fix : ∀ n, M.mem n M.omega → M.app j n = n)
    (stock : ∀ f, M.mem f W → M.Map f D A) :
    ∃ F U q μ, SeedSection M j D z F ∧ SeedFilter M D F ∧ SeedOmegaIntersection M D F ∧
      M.Map q W U ∧ M.Onto q W U ∧ InternallyWellFounded M U μ ∧
      (∀ f g, M.mem f W → M.mem g W → (M.app q f = M.app q g ↔ modSeed M D F f g true)) ∧
      (∀ f g, M.mem f W → M.mem g W →
        (M.atPair μ (M.app q f) (M.app q g) ↔ modSeed M D F f g false)) := by
  have tr := v.trans h.1.1 (at_top _ _)
  obtain ⟨F,uf,whole,proper,up,meet,_⟩ := derived_seed_finite e tr yn (rank_power_mem h v d) seed
  have flt : SeedFilter M D F := ⟨whole,proper,up,meet⟩
  have cc := actual_rank_derived_seed_complete h v rfl e yn d seed uf fixW fix
  obtain ⟨U,q,μ,qm,on,qe,qr⟩ := intrinsic_bounded_seed_quotient flt stock
  exact ⟨F,U,q,μ,uf,flt,cc,qm,on,intrinsic_quotient_wf_of_complete cc stock qm on qr,qe,qr⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
