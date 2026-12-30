import IU13BMountWitnessEquivalent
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

theorem Implements.holds (e : Implements M A B α F I C K)
    (r : TruthCodes M P A B I) (p : Local M P) (ap : M.mem A P)
    (cart : M.Product M.omega A W) (k : M.Rel (M.power W) A R (SkOp M A C M.omega))
    (sub : M.sub U A) (st : Stable M K U) :
    Holds M A (M.adjoin (M.adjoin B α) F) R U := by
  have z : ∀ b y, Program M A B α F I C b M.empty y → M.mem y U :=
    fun b y h => st _ _ _ ((e _ _ _).mpr h) (fun _ _ m => (M.laws.empty_spec _ m).elim)
  refine ⟨?_,?_,?_⟩
  · intro x h
    rcases (M.adjoin_iff _ _ _).mp h with a|rfl
    · rcases (M.adjoin_iff _ _ _).mp a with b|rfl
      · exact z _ _ (.inl ⟨rfl,rfl,b⟩)
      exact z _ _ (.inr (.inl ⟨rfl,rfl,rfl⟩))
    exact z _ _ (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)))
  · intro s m sa
    have ms : M.Map s M.omega A := ⟨m.1,fun _ l => ⟨sub _ (m.2 _ l).1,(m.2 _ l).2⟩⟩
    have g : Program M A B α F I C (M.ordered (num M 3) M.empty) s s :=
      .inr (.inr (.inr (.inl ⟨rfl,rfl,sa,ms⟩)))
    exact st _ _ _ ((e _ _ _).mpr g) (fun _ _ t => (pair_domain m t).2)
  intro n nw s m y ya a
  have ms : M.Map s n A := ⟨m.1,fun _ l => ⟨sub _ (m.2 _ l).1,(m.2 _ l).2⟩⟩
  obtain ⟨b,t⟩ := (action_iff r p ap).mpr ((k.2 _ _ (row_bound cart nw ms) ya).mp a)
  exact st b s y ((e _ _ _).mpr (.inr (.inr (.inr (.inr t))))) (fun _ _ g => (pair_domain m g).2)
end Calculus
end IU13B1.Neeman
