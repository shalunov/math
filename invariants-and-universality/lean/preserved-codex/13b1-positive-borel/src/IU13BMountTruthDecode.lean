import IU13BMountTruthComposite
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

namespace Calculus
open HullCode
variable {f h b c d t' I' T' : M.obj}

def InternalStep (M : ZFCModel.{0}) (P z w n V i j h s E : M.obj) :=
  (M.mem i n ∧ M.mem j n ∧ s = z ∧
    ((h = z ∧ ReadSet M P V E (AtRow M P i j True)) ∨
     (h = w ∧ ReadSet M P V E (AtRow M P i j False)))) ∨
  (j = n ∧ ∃ D, M.mem D P ∧ ∃ F, M.mem F P ∧ SubIn M P D V ∧ SubIn M P F V ∧
    TwoIn M P z w n D F s ∧ CompositeIn M P z w n V i h D F E)

theorem step_iff (p : FiniteCore M P) (ap : M.mem A P) (vp : M.mem V P)
    (ep : M.mem E P) (sp : M.mem s P) (nw : M.mem n M.omega) (c : codes M n A V) :
    InternalStep M P (num M 0) (num M 1) n V i j h s E ↔ Step M n A V i j h s E := by
  have zp := p.trans _ p.nat _ (num_mem M 0)
  have wp := p.trans _ p.nat _ (num_mem M 1)
  have np := p.trans _ p.nat _ nw
  unfold InternalStep Step
  apply or_congr
  · refine and_congr_right fun u => and_congr_right fun v => ?_
    rw [atRow_iff p.trans ap vp ep c u v,atRow_iff p.trans ap vp ep c u v]
    rfl
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨D,d,F,f,g,k,t,q⟩
    have r := (sub_iff p.trans d).mp g
    exact ⟨D,F,r,(sub_iff p.trans f).mp k,(two_iff p.trans np zp wp sp).mp ⟨d,f,t⟩,
      (composite_iff p.trans vp ep c d r).mp q⟩
  rintro ⟨D,F,g,k,t,q⟩
  obtain ⟨d,f,o⟩ := (two_iff p.trans np zp wp sp).mpr t
  exact ⟨D,d,F,f,(sub_iff p.trans d).mpr g,(sub_iff p.trans f).mpr k,o,
    (composite_iff p.trans vp ep c d g).mpr q⟩
end Calculus
end IU13B1.Neeman
