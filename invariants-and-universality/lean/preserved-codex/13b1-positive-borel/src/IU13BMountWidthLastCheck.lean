import IU13BMountWidthLocalNormal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
open IU16410.ZFCModel.Bank13B2 IU13B1.RankClock
namespace Derived
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c δ W' : M.obj}
set_option maxHeartbeats 20000000
def LastCheck (M : ZFCModel.{0}) (X a t : M.obj) :=
  ∃ i, M.mem i X ∧ ∃ b, M.mem b X ∧ OrderedIn M X a i b ∧
  ∃ h, M.mem h X ∧ ∃ S, M.mem S X ∧ OrderedIn M X b h S ∧
  ∃ x, M.mem x X ∧ ∃ y, M.mem y X ∧ graphIn M X t h x ∧
    graphIn M X t i y ∧ graphIn M X S x y

theorem last_check_adm (M : ZFCModel.{0}) :
    Adm M (fun X v => LastCheck M X (v 2) (v 4)) := by
  have a := ordered_test M 2 0 1 (by decide) (by decide) (by decide)
  have b := ordered_test M 1 3 5 (by decide) (by decide) (by decide)
  have c := graphIn_adm_wide M 10 4 3 6 (by decide) (by decide) (by decide)
  have d := graphIn_adm_wide M 10 4 0 7 (by decide) (by decide) (by decide)
  have e := graphIn_adm_wide M 10 5 6 7 (by decide) (by decide) (by decide)
  have inner := (b.and (((c.and (d.and e)).some 7).some 6)).some 5 |>.some 3
  refine (((a.and inner).some 1).some 0).congr ?_
  intro X v
  simp (disch := decide) only [LastCheck,Function.update_self,Function.update_of_ne]
end Derived
end IU13B1.Neeman
