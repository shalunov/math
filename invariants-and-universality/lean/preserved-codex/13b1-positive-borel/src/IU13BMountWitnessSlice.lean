import IU13BMountWitnessRow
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

open HullCode.Book

def Slice (M : ZFCModel.{0}) (P p y : M.obj) :=
  ∃ E, M.mem E P ∧ ∃ z, M.mem z P ∧ OrderedIn M P p E z ∧
  ∃ s, M.mem s P ∧ ∃ i, M.mem i P ∧ OrderedIn M P z s i ∧ RowWitness M P E s i y

theorem slice_adm (M : ZFCModel.{0}) :
    Adm M (fun P v => Slice M P (v 2) (v 4)) := by
  have u := ordered_wide M 2 5 6 (by decide) (by decide) (by decide)
  have v := ordered_wide M 6 7 8 (by decide) (by decide) (by decide)
  have t := rowWitness_adm M 5 7 8 4 (by decide) (by decide) (by decide) (by decide)
  exact ((u.and (((v.and t).some 8).some 7)).some 6).some 5

theorem fiber_inside (p : Local M P) (ap : M.mem A P)
    (sp : M.mem s P) (ep : M.mem E P) (ip : M.mem i P) (ms : M.Map s n A)
    (mt : ∀ t, M.mem t E → M.Map t n A) (a : SkFiber M A n E i s D) : M.mem D P := by
  have u := p.ordered sp ip
  have z := p.ordered ep u
  obtain ⟨L,lp,l⟩ := p.sep ap z (Slice M) (slice_adm _)
  have e : L = D := by
    apply M.laws.ext
    intro y
    rw [l,a]
    constructor
    · rintro ⟨ya,_,e,_,v,r,_,f,_,g,o,b⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff p.trans z e v).mp r)
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff p.trans u f g).mp o)
      exact ⟨ya,(rowWitness_iff p.trans sp ep ip (p.trans _ ap _ ya) ms mt).mp b⟩
    rintro ⟨ya,b⟩
    exact ⟨ya,_,ep,_,u,(ordered_in_iff p.trans z ep u).mpr rfl,
      _,sp,_,ip,(ordered_in_iff p.trans u sp ip).mpr rfl,
      (rowWitness_iff p.trans sp ep ip (p.trans _ ap _ ya) ms mt).mpr b⟩
  exact e ▸ lp
end Calculus
end IU13B1.Neeman
