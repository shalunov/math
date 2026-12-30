import IU13BMountWitnessSeeds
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

def Sequence (M : ZFCModel.{0}) (A b s y : M.obj) :=
  b = M.ordered (num M 3) M.empty ∧ y = s ∧ M.mem s A ∧ M.Map s M.omega A

theorem sequence_rule (p : Local M P) (ap : M.mem A P) : Expresses M P (Sequence M A) := by
  have z := p.trans _ p.nat _ (num_mem M 0)
  have bp := p.ordered (p.trans _ p.nat _ (num_mem M 3)) z
  have r := p.ordered p.nat ap
  have d := p.ordered bp r
  let a' : Predicate M := fun X d b s y =>
    y = s ∧ ∃ t, M.mem t X ∧ OrderedIn M X d b t ∧
      ∃ n, M.mem n X ∧ ∃ A, M.mem A X ∧ OrderedIn M X t n A ∧ M.mem y A ∧ MapInRank M X n A y
  have o := ordered_wide M 2 0 4 (by decide) (by decide) (by decide)
  have v := ordered_wide M 4 0 1 (by decide) (by decide) (by decide)
  have e : Expressible M a' := (equal M 3 1).and
    ((o.and (((v.and ((member M 3 1).and (mapInRank_adm M))).some 1).some 0)).some 4)
  refine ⟨_,d,a',e,?_⟩
  intro b s y u g _
  constructor
  · rintro ⟨rfl,_,x,q,_,l,_,h,t,c,m⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff p.trans d u x).mp q)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff p.trans r l h).mp t)
    exact ⟨rfl,rfl,c,(mapInRank_iff p.trans p.nat ap g).mp m⟩
  rintro ⟨rfl,rfl,c,m⟩
  exact ⟨rfl,_,r,(ordered_in_iff p.trans d bp r).mpr rfl,_,p.nat,_,ap,
    (ordered_in_iff p.trans r p.nat ap).mpr rfl,c,(mapInRank_iff p.trans p.nat ap g).mpr m⟩
end Calculus
end IU13B1.Neeman
