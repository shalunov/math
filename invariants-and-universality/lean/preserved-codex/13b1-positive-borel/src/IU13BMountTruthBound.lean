import IU13BMountTruthReadback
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

theorem Step.label_mem (a : Step M n A V i j h s E) (p : FiniteCore M B)
    (nw : M.mem n M.omega) : M.mem (Label M n i j h) B := by
  have m := p.trans _ p.nat _ nw
  have x := p.trans _ p.nat _ (num_mem M 0)
  have y := p.trans _ p.nat _ (num_mem M 1)
  have r : M.mem i B ∧ M.mem j B ∧ M.mem h B := by
    rcases a with ⟨u,v,_,t⟩|⟨rfl,_,_,_,_,_,c⟩
    · exact ⟨p.trans _ m _ u,p.trans _ m _ v,t.elim (fun d => d.1.symm ▸ x) (fun d => d.1.symm ▸ y)⟩
    rcases c with ⟨u,z,_⟩|⟨u,z,_⟩|⟨u,z,_⟩
    · exact ⟨u.symm ▸ m,m,z.symm ▸ x⟩
    · exact ⟨u.symm ▸ m,m,z.symm ▸ y⟩
    exact ⟨p.trans _ m _ u,m,z.symm ▸ x⟩
  exact p.ordered m (p.ordered r.1 (p.ordered r.2.1 r.2.2))

def TruthBox (M : ZFCModel.{0}) (P A W : M.obj) :=
  ∀ n V E, M.mem n M.omega → codes M n A V → M.mem E P → M.sub E V → M.atPair W n E

theorem Step.row (a : Step M n A V i j h s E)
    (p : FiniteCore M P) (nw : M.mem n M.omega) (c : codes M n A V)
    (w : TruthBox M P A W) (sp : M.mem s P) :
    ∃ d, Arity M d ∧ M.Map s d W := by
  rcases a with ⟨_,_,rfl,_⟩|⟨_,D,F,d,f,rfl,_⟩
  · exact ⟨_,.inl (num_mem _ _),empty_map _ _⟩
  obtain ⟨u,v,_⟩ := (two_iff p.trans (p.trans _ p.nat _ nw) (p.trans _ p.nat _ (num_mem M 0))
    (p.trans _ p.nat _ (num_mem M 1)) sp).mpr rfl
  exact ⟨_,.inl (num_mem _ _),two_map (w _ _ _ nw c u d) (w _ _ _ nw c v f)⟩
end Calculus
end IU13B1.Neeman
