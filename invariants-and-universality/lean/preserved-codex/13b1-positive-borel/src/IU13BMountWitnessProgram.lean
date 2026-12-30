import IU13BMountWitnessExact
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

def Program (M : ZFCModel.{0}) (A B α F I C b s y : M.obj) :=
  Seed M B b s y ∨ Fixed M 1 α b s y ∨ Fixed M 2 F b s y ∨ Sequence M A b s y ∨ Action M A I C b s y

theorem unequal {a d : Nat} (n : a ≠ d) (r : b = M.ordered (num M a) u)
    (q : b = M.ordered (num M d) v) : False :=
  num_ne M n (ordered_inj (M := M) (r.symm.trans q)).1

theorem Program.unique (r : TruthCodes M P A B I) (u : Agreement M P A C J)
    (z : Program M A B α F I C b s x) (v : Program M A B α F I C b s y) : x = y := by
  rcases z with ⟨l,_,_⟩|⟨l,_,a⟩|⟨l,_,a⟩|⟨l,a,_⟩|⟨c,i,n,E,D,l,t⟩ <;>
    rcases v with ⟨m,_,_⟩|⟨m,_,d⟩|⟨m,_,d⟩|⟨m,d,_⟩|⟨c',i',n',E',D',m,q⟩
  all_goals try exact (unequal (M := M) (by decide) l m).elim
  · exact (ordered_inj (M := M) (l.symm.trans m)).2
  · exact a.trans d.symm
  · exact a.trans d.symm
  · exact a.trans d.symm
  exact Action.unique r u ⟨_,_,_,_,_,l,t⟩ ⟨_,_,_,_,_,m,q⟩

theorem Program.shape (r : TruthCodes M P A B I) (u : Agreement M P A C J)
    (f : FiniteCore M B) (ba : M.sub B A) (aa : M.mem α A) (fa : M.mem F A)
    (z : Program M A B α F I C b s y) :
    M.mem b B ∧ M.mem y A ∧ ∃ n, Arity M n ∧ M.Map s n A := by
  have h (k : Nat) := f.trans _ f.nat _ (num_mem M k)
  rcases z with ⟨rfl,rfl,t⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,t,m⟩|⟨c,i,n,E,D,rfl,g,l,m,_,v⟩
  · exact ⟨f.ordered (h 0) t,ba _ t,_,.inl (num_mem _ _),empty_map _ _⟩
  · exact ⟨f.ordered (h 1) (h 0),aa,_,.inl (num_mem _ _),empty_map _ _⟩
  · exact ⟨f.ordered (h 2) (h 0),fa,_,.inl (num_mem _ _),empty_map _ _⟩
  · exact ⟨f.ordered (h 3) (h 0),t,_,.inr rfl,m⟩
  obtain ⟨cb,nw,_⟩ := r.typed _ _ _ g
  obtain ⟨_,w⟩ := u.graph
  exact ⟨f.ordered (h 4) (f.ordered cb (f.trans _ f.nat _ (M.omega_ord.1 _ nw _ l))),
    (pair_domain w v).2,_,.inl nw,m⟩
end Calculus
end IU13B1.Neeman
