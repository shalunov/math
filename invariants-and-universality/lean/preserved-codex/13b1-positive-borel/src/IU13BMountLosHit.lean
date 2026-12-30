import IU13BMountLosRank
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

namespace Los
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}

def Hit (M : ZFCModel.{0}) (Y D C i k y : M.obj) :=
  ∃ t, M.mem t Y ∧ M.mem t D ∧ graphIn M Y t i y ∧
    ∀ j, M.mem j Y → j ≠ i → ∀ f, M.mem f Y → graphIn M Y C j f →
      ∀ x, M.mem x Y → graphIn M Y t j x → graphIn M Y f k x

def PickTest (M : ZFCModel.{0}) : Test M :=
  fun Y p k y =>
    ∃ D, M.mem D Y ∧ ∃ b, M.mem b Y ∧ OrderedIn M Y p D b ∧
    ∃ C, M.mem C Y ∧ ∃ i, M.mem i Y ∧ OrderedIn M Y b C i ∧
    ((∃ z, M.mem z Y ∧ Hit M Y D C i k z) → Hit M Y D C i k y)

theorem pick_adm (M : ZFCModel.{0}) : AdmittedTest M (PickTest M) := by
  have a := ordered_test M 2 0 1 (by decide) (by decide) (by decide)
  have b := ordered_test M 1 3 6 (by decide) (by decide) (by decide)
  have d := graphIn_adm_wide M 17 7 6 5 (by decide) (by decide) (by decide)
  have e := graphIn_adm_wide M 17 3 8 9 (by decide) (by decide) (by decide)
  have g := graphIn_adm_wide M 17 7 8 10 (by decide) (by decide) (by decide)
  have f := graphIn_adm_wide M 17 9 4 10 (by decide) (by decide) (by decide)
  have r := ((((equal M 8 6).neg).imp ((e.imp ((g.imp f).all 10)).all 9)).all 8)
  have u := ((member M 7 0).and (d.and r)).some 7
  have v := ((b.and ((u.some 5).imp u)).some 6).some 3
  exact ((a.and v).some 1).some 0
end Los
end IU13B1.Neeman
