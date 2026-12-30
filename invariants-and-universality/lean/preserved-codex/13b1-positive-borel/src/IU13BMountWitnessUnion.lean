import IU13BMountWitnessSlice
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

/-- An operation defined over P with an internal parameter. -/
def Expresses (M : ZFCModel.{0}) (P : M.obj) (R : M.obj → M.obj → M.obj → Prop) :=
  ∃ d, M.mem d P ∧ ∃ t : Predicate M, Expressible M t ∧
    ∀ b s y, M.mem b P → M.mem s P → M.mem y P → (t P d b s y ↔ R b s y)

def EitherRule (M : ZFCModel.{0}) (t u : Predicate M) : Predicate M := fun P d b s y =>
  ∃ i, M.mem i P ∧ ∃ j, M.mem j P ∧ OrderedIn M P d i j ∧
    ((∃ k, M.mem k P ∧ k = i ∧ t P k b s y) ∨ (∃ k, M.mem k P ∧ k = j ∧ u P k b s y))

theorem either_rule {t u : Predicate M} (a : Expressible M t) (l : Expressible M u) :
    Expressible M (EitherRule M t u) := by
  have o := ordered_wide M 2 4 5 (by decide) (by decide) (by decide)
  exact ((o.and ((((equal M 2 4).and a).some 2).or (((equal M 2 5).and l).some 2))).some 5).some 4

theorem Expresses.union {R T : M.obj → M.obj → M.obj → Prop}
    (r : Expresses M P R) (z : Expresses M P T) (p : Local M P) :
    Expresses M P (fun b s y => R b s y ∨ T b s y) := by
  obtain ⟨i,ip,t,a,h⟩ := r
  obtain ⟨j,jp,u,l,g⟩ := z
  have d := p.ordered ip jp
  refine ⟨_,d,_,either_rule a l,?_⟩
  intro b s y m n q
  dsimp only
  rw [← h b s y m n q,← g b s y m n q]
  constructor
  · rintro ⟨_,x,_,v,o,f⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff p.trans d x v).mp o)
    rcases f with ⟨_,_,rfl,t'⟩|⟨_,_,rfl,u'⟩
    · exact .inl t'
    exact .inr u'
  intro f
  refine ⟨_,ip,_,jp,(ordered_in_iff p.trans d ip jp).mpr rfl,?_⟩
  exact f.imp (fun k => ⟨_,ip,rfl,k⟩) (fun k => ⟨_,jp,rfl,k⟩)
end Calculus
end IU13B1.Neeman
