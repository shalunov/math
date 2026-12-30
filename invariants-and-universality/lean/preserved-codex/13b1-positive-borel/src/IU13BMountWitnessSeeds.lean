import IU13BMountWitnessUnion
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

def Seed (M : ZFCModel.{0}) (B b s y : M.obj) :=
  b = M.ordered (num M 0) y ∧ s = M.empty ∧ M.mem y B

def Fixed (M : ZFCModel.{0}) (k : Nat) (a b s y : M.obj) :=
  b = M.ordered (num M k) M.empty ∧ s = M.empty ∧ y = a

theorem seed_rule (p : Local M P) (bp : M.mem B P) : Expresses M P (Seed M B) := by
  have z := p.trans _ p.nat _ (num_mem M 0)
  have o := ordered_wide M 2 4 5 (by decide) (by decide) (by decide)
  have h := ordered_wide M 0 4 3 (by decide) (by decide) (by decide)
  let a : Predicate M := fun X d b s y =>
    ∃ i, M.mem i X ∧ ∃ j, M.mem j X ∧ OrderedIn M X d i j ∧
      OrderedIn M X b i y ∧ s = i ∧ M.mem y j
  have e : Expressible M a := ((o.and (h.and ((equal M 1 4).and (member M 3 5)))).some 5).some 4
  have dp := p.ordered z bp
  refine ⟨_,dp,a,e,?_⟩
  intro b s y u _ v
  constructor
  · rintro ⟨_,x,_,k,t,r,l,g⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff p.trans dp x k).mp t)
    exact ⟨(ordered_in_iff p.trans u z v).mp r,l,g⟩
  rintro ⟨r,l,g⟩
  exact ⟨_,z,_,bp,(ordered_in_iff p.trans dp z bp).mpr rfl,(ordered_in_iff p.trans u z v).mpr r,l,g⟩

theorem fixed_rule (p : Local M P) (k : Nat) (ap : M.mem a P) :
    Expresses M P (Fixed M k a) := by
  have z := p.trans _ p.nat _ (num_mem M 0)
  have bp := p.ordered (p.trans _ p.nat _ (num_mem M k)) z
  have r := p.ordered z ap
  have d := p.ordered bp r
  let a' : Predicate M := fun X d b s y =>
    ∃ t, M.mem t X ∧ OrderedIn M X d b t ∧ OrderedIn M X t s y
  have o := ordered_wide M 2 0 4 (by decide) (by decide) (by decide)
  have v := ordered_wide M 4 1 3 (by decide) (by decide) (by decide)
  have e : Expressible M a' := (o.and v).some 4
  refine ⟨_,d,a',e,?_⟩
  intro b s y u g l
  constructor
  · rintro ⟨_,x,q,t⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff p.trans d u x).mp q)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff p.trans r g l).mp t)
    exact ⟨rfl,rfl,rfl⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact ⟨_,r,(ordered_in_iff p.trans d bp r).mpr rfl,(ordered_in_iff p.trans r z ap).mpr rfl⟩
end Calculus
end IU13B1.Neeman
