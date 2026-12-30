import IU13BMountPolicySequence
import IU13BMountPolicyBefore
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

theorem crossing (tm : M.Map T M.omega M.omega) (inj : M.InjOn T M.omega)
    (mw : M.mem m M.omega) :
    ∃ b, M.mem b M.omega ∧ ∀ i, M.mem i M.omega → M.mem b i →
      ∃ n, M.mem n M.omega ∧ M.mem m n ∧ ¬ M.mem (M.app T n) i ∧
        ∀ j, M.mem j n → M.mem (M.app T j) i := by
  obtain ⟨b,bw,u⟩ := bounded_indices tm _ (M.laws.infinity.1.2 _ mw)
  refine ⟨b,bw,?_⟩
  intro i iw bi
  obtain ⟨n,nw,v,w⟩ := least_crossing tm inj iw
  refine ⟨n,nw,?_,v,w⟩
  have no (j : M.mem n (M.succ m)) : False :=
    v (M.omega_ord.2.1 _ iw _ bi _ (u _ _ j (tm.2 _ nw).2))
  rcases M.omega_ord.2.2 _ _ nw mw with h|h|h
  · exact (no ((M.mem_succ _ _).mpr (.inr h))).elim
  · exact (no ((M.mem_succ _ _).mpr (.inl h))).elim
  exact h

theorem take_at_crossing (fm : M.Map F M.omega W) (iw : M.mem i M.omega)
    (tw : M.mem t M.omega) (min : LeastLegal M A F h t)
    (le : ¬ M.mem t i) (ok : M.atPair A h (M.app F i)) : t = i := by
  rcases M.omega_ord.2.2 _ _ tw iw with e|e|e
  · exact e
  · exact (le e).elim
  exact (min.2 _ e ⟨_,(fm.2 _ iw).2,ok⟩).elim

end Policies
end Arena
end IU13B1.Neeman
