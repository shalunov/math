import IU13BMountTruthWrite
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u v : M.obj}
variable {S T : M.obj}
variable {G J μ q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α : M.obj}

namespace Calculus
open HullCode
variable {f h b c d t' I' T' : M.obj}

open HullCode.Book

def GeneratedAt (M : ZFCModel.{0}) (P V U n E : M.obj) :=
  M.mem E P ∧ M.sub E V ∧ M.atPair U n E

variable (p : Local M P) (ap : M.mem A P) (w : Words M P A S)
    (k : Written M (TruthRule M) P B W (Parameters M S) K)
    (st : Stable M K U) (nw : M.mem n M.omega) (e : V = M.app S n)
include p ap w k st nw e

theorem make_atom {mode : Prop} (u : M.mem i n) (v : M.mem j n)
    (a : atom M V E i j mode) : GeneratedAt M P V U n E := by
  subst V
  have np := p.trans _ p.nat _ nw
  have vp := edge_mem p.trans w.inside (w.read _ nw)
  obtain ⟨ep,sub⟩ := p.atom_mem np ap vp (w.exact_at _ nw) u v a
  have h : ∃ z, Step M n A (M.app S n) i j z M.empty E := by
    by_cases m : mode
    · have b : mode = True := propext (iff_true_intro m)
      exact ⟨_,.inl ⟨u,v,rfl,.inl ⟨rfl,b ▸ a⟩⟩⟩
    have b : mode = False := propext (iff_false_intro m)
    exact ⟨_,.inl ⟨u,v,rfl,.inr ⟨rfl,b ▸ a⟩⟩⟩
  obtain ⟨z,r⟩ := h
  have t := k.insert w p ap (p.trans _ p.nat _ (num_mem M 0)) ep nw sub r
  exact ⟨ep,sub,st _ _ _ t (fun _ _ q => (M.laws.empty_spec _ q).elim)⟩

theorem make_operation (d : GeneratedAt M P V U n D) (f : GeneratedAt M P V U n F)
    (z : M.mem E P ∧ M.sub E V) (a : Composite M n A V i h D F E) :
    GeneratedAt M P V U n E := by
  subst V
  have np := p.trans _ p.nat _ nw
  have r : Step M n A (M.app S n) i n h (two M (M.ordered n D) (M.ordered n F)) E :=
    .inr ⟨rfl,D,F,d.2.1,f.2.1,rfl,a⟩
  have b := two_mem p.toFiniteCore (p.ordered np d.1) (p.ordered np f.1)
  have t := k.insert w p ap b z.1 nw z.2 r
  have m := two_map d.2.2 f.2.2
  exact ⟨z.1,z.2,st _ _ _ t (fun _ _ q => (pair_domain m q).2)⟩
end Calculus
end IU13B1.Neeman
