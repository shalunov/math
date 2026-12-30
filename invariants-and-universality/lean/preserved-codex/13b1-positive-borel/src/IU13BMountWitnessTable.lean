import IU13BMountWitnessProgram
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

def Implements (M : ZFCModel.{0}) (A B α F I C K : M.obj) :=
  ∀ b s y, M.atPair K (M.ordered b s) y ↔ Program M A B α F I C b s y

theorem witness_table (p : Local M P) (l : Bounds M P) (ap : M.mem A P) (bp : M.mem B P)
    (r : TruthCodes M P A B I) (u : Agreement M P A C J) (f : FiniteCore M B)
    (ba : M.sub B A) (aa : M.mem α A) (fa : M.mem F A) :
    ∃ K, M.mem K P ∧ Rules M B A K ∧ Implements M A B α F I C K := by
  have ex : Expresses M P (Program M A B α F I C) :=
    (seed_rule p bp).union ((fixed_rule p 1 (p.trans _ ap _ aa)).union
      ((fixed_rule p 2 (p.trans _ ap _ fa)).union
        ((sequence_rule p ap).union (action_rule p ap r u) p) p) p) p
  obtain ⟨a,dp,T,g,h⟩ := ex
  have shape := fun {b s y} (z : Program M A B α F I C b s y) => z.shape r u f ba aa fa
  obtain ⟨K,k⟩ := write g p l bp ap dp
    (fun b s y e d m t => shape ((h _ _ _ e d m).mp t))
    (fun b s x y e d i j t t' => Program.unique r u
      ((h _ _ _ e d i).mp t) ((h _ _ _ e d j).mp t'))
  refine ⟨_,k.inside,k.rule,?_⟩
  intro b s y
  rw [k.spec]
  constructor
  · exact fun ⟨e,d,m,t⟩ => (h _ _ _ e d m).mp t
  intro z
  obtain ⟨bb,ya,_⟩ := shape z
  have e := p.trans _ bp _ bb
  have m := p.trans _ ap _ ya
  have d : M.mem s P := by
    rcases z with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,v,_⟩|⟨_,_,_,_,_,_,q,_,a',_⟩
    · exact p.trans _ p.nat _ (num_mem M 0)
    · exact p.trans _ p.nat _ (num_mem M 0)
    · exact p.trans _ p.nat _ (num_mem M 0)
    · exact p.trans _ ap _ v
    exact p.words (p.trans _ ap) (r.typed _ _ _ q).2.1 a'
  exact ⟨e,d,m,(h _ _ _ e d m).mpr z⟩
end Calculus
end IU13B1.Neeman
