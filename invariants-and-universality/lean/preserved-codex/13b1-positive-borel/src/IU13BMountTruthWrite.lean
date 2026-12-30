import IU13BMountTruthBound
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

theorem Words.instructions (w : Words M P A S) (p : Local M P) (l : Bounds M P)
    (ap : M.mem A P) (bp : M.mem B P) (b' : FiniteCore M B)
    (wp : M.mem W P) (t : TruthBox M P A W) :
    ∃ K, Written M (TruthRule M) P B W (Parameters M S) K := by
  apply write (truth_adm M) p l bp wp (finite_parameters p.toFiniteCore w.inside)
  · intro b s y u v z a
    obtain ⟨n,i,j,h,E,nw,rfl,rfl,ep,sub,q⟩ := w.decode p ap u v z a
    have c := w.exact_at _ nw
    exact ⟨q.label_mem b' nw,t _ _ _ nw c ep sub,q.row p.toFiniteCore nw c t v⟩
  intro b s x y u v xp yp a d
  obtain ⟨n,i,j,h,E,_,e,rfl,_,_,q⟩ := w.decode p ap u v xp a
  obtain ⟨n',i',j',h',D,_,e',rfl,_,_,q'⟩ := w.decode p ap u v yp d
  obtain ⟨rfl,rfl,rfl,rfl⟩ := label_inj (M := M) (e.symm.trans e')
  rw [q.unique q']

theorem Written.insert (k : Written M (TruthRule M) P B W (Parameters M S) K)
    (w : Words M P A S) (p : Local M P) (ap : M.mem A P)
    (sp : M.mem s P) (ep : M.mem E P) (nw : M.mem n M.omega)
    (sub : M.sub E (M.app S n)) (step : Step M n A (M.app S n) i j h s E) :
    M.atPair K (M.ordered (Label M n i j h) s) (M.ordered n E) := by
  have b := step.label_mem p.toFiniteCore nw
  exact (k.spec _ _ _).mpr ⟨b,sp,p.ordered (p.trans _ p.nat _ nw) ep,w.encode p ap b sp ep nw sub step⟩
end Calculus
end IU13B1.Neeman
