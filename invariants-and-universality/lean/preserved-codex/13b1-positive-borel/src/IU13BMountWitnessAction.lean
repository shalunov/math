import IU13BMountWitnessLists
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

def Action (M : ZFCModel.{0}) (A I C b s y : M.obj) :=
  ∃ c i n E D, b = M.ordered (num M 4) (M.ordered c i) ∧
    M.atPair I c (M.ordered n E) ∧ M.mem i n ∧ M.Map s n A ∧
    SkFiber M A n E i s D ∧ M.atPair C D y

theorem Action.unique (r : TruthCodes M P A B I) (u : Agreement M P A C J)
    (h : Action M A I C b s x) (k : Action M A I C b s y) : x = y := by
  obtain ⟨c,i,n,E,D,m,a,_,_,d,v⟩ := h
  obtain ⟨c',i',n',E',D',m',a',_,_,d',v'⟩ := k
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (ordered_inj (M := M) (m.symm.trans m')).2
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (r.single _ _ _ a a')
  have eq : D = D' := M.laws.ext _ _ fun z => (d _).trans (d' _).symm
  subst D'
  obtain ⟨_,mc⟩ := u.graph
  exact (map_at mc v).symm.trans (map_at mc v')

def ActIn (M : ZFCModel.{0}) (P A I J b s y : M.obj) :=
  ∃ c, M.mem c P ∧ ∃ i, M.mem i P ∧ OrderedIn M P b c i ∧
  ∃ n, M.mem n P ∧ M.mem i n ∧ ∃ E, M.mem E P ∧
  ∃ t, M.mem t P ∧ OrderedIn M P t n E ∧ graphIn M P I c t ∧ MapInRank M P n A s ∧
  ∃ D, M.mem D P ∧ ReadSet M P A D (RowWitness M P E s i) ∧ graphIn M P J D y

end Calculus
end IU13B1.Neeman
