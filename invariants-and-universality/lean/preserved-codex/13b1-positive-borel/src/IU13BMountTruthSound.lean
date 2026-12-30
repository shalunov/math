import IU13BMountTruthFull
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

theorem valid (p : Local M P) (ap : M.mem A P) (w : Words M P A S)
    (k : Written M (TruthRule M) P B W (Parameters M S) K)
    (least : ∀ L, Stable M K L → M.sub U L)
    (ev : M.atPair U n E) (cl : Closed M n A A (M.app S n) (M.app S n) R) :
    M.atPair R E E := by
  obtain ⟨L,l⟩ := M.cut W (push n (M.env R))
    (fun v => ∀ D, v 0 = M.ordered (v 1) D → M.atPair (v 2) D D) (by sets16410)
  change ∀ y, M.mem y L ↔ M.mem y W ∧ ∀ D, y = M.ordered n D → M.atPair R D D at l
  suffices h : Stable M K L from ((l _).mp (least _ h _ ev)).2 _ rfl
  intro b s y t prev
  refine (l _).mpr ⟨(k.rule.shape _ _ _ t).2.1,?_⟩
  obtain ⟨u,v,z,a⟩ := (k.spec _ _ _).mp t
  obtain ⟨m,i,j,h,F,_,_,rfl,_,_,q⟩ := w.decode p ap u v z a
  intro D e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  rcases q with ⟨i',j',_,⟨_,d⟩|⟨_,d⟩⟩|⟨_,Y,Z,_,_,rfl,o⟩
  · exact cl.atoms _ _ i' j' _ _ (.inl ⟨d,d⟩)
  · exact cl.atoms _ _ i' j' _ _ (.inr ⟨d,d⟩)
  have y' := ((l _).mp (prev (num M 0) (M.ordered m Y)
      ((M.laws.pair_spec _ _ _).mpr (.inl rfl)))).2 _ rfl
  have z' := ((l _).mp (prev (num M 1) (M.ordered m Z)
      ((M.laws.pair_spec _ _ _).mpr (.inr rfl)))).2 _ rfl
  rcases o with ⟨_,_,o⟩|⟨_,_,o⟩|⟨u,_,o⟩
  · exact cl.neg _ _ y' _ _ o o
  · exact cl.conj _ _ _ _ y' z' _ _ o o
  exact cl.some _ u _ _ y' _ _ o o
end Calculus
end IU13B1.Neeman
