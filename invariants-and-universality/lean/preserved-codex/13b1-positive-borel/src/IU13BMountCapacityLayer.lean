import IU13BMountCapacity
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
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace Capacity
open Calculus
variable {b c f h k m v' a' s' t' i' j' : M.obj}

def Labels (M : ZFCModel.{0}) (P A b f : M.obj) :=
  (∀ x, M.mem x P → SubIn M P x A →
    ∃ y, M.mem y P ∧ M.mem y b ∧ graphIn M P f x y) ∧
  ∀ x, M.mem x P → ∀ z, M.mem z P → ∀ y, M.mem y P →
     graphIn M P f x y → graphIn M P f z y → x = z

def Layer (M : ZFCModel.{0}) (P H ρ i d : M.obj) :=
  ∃ A, M.mem A P ∧ graphIn M P H i A ∧ ∃ b, M.mem b P ∧ M.mem b ρ ∧
    ∃ f, M.mem f P ∧ OrderedIn M P d b f ∧ Labels M P A b f

def LayerTest (M : ZFCModel.{0}) : Test M := fun P p i d =>
  ∃ H, M.mem H P ∧ ∃ ρ, M.mem ρ P ∧ OrderedIn M P p H ρ ∧ Layer M P H ρ i d

theorem layer_adm (M : ZFCModel.{0}) : AdmittedTest M (LayerTest M) := by
  have o := ordered_wide M 2 6 7 (by decide) (by decide) (by decide)
  have t := ordered_wide M 5 9 10 (by decide) (by decide) (by decide)
  have g := graphIn_adm_wide M 18 6 4 8 (by decide) (by decide) (by decide)
  have a := graphIn_adm_wide M 18 10 11 12 (by decide) (by decide) (by decide)
  have u := graphIn_adm_wide M 18 10 13 12 (by decide) (by decide) (by decide)
  have r := ((member M 14 11).imp (member M 14 8)).all 14
  have s := (r.imp (((member M 12 9).and a).some 12)).all 11
  have l := (((a.imp (u.imp (equal M 11 13))).all 12).all 13).all 11
  have h := (g.and (((member M 9 7).and ((t.and (s.and l)).some 10)).some 9)).some 8
  exact ((o.and h).some 7).some 6

theorem power_labels (p : Local M P) (bp : M.mem b P)
    (fp : M.mem f P) (q : PowAt M P A W) (m : M.Map f W b) (h : M.InjOn f W) :
    Labels M P A b f := by
  constructor
  · intro x xp xa
    have a := m.2 _ ((q _).mpr ⟨xp,(sub_iff p.trans xp).mp xa⟩)
    have yp := p.trans _ bp _ a.1
    exact ⟨_,yp,a.1,(graphIn_iff p.trans fp xp yp).mpr a.2⟩
  intro x xp z zp y yp u v
  have r := (graphIn_iff p.trans fp xp yp).mp u
  have t := (graphIn_iff p.trans fp zp yp).mp v
  exact h _ _ (pair_domain m r).1 (pair_domain m t).1 ((map_at m r).trans (map_at m t).symm)
end Capacity
end IU13B1.Neeman
