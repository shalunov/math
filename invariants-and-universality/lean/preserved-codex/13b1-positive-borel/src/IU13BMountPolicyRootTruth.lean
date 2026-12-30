import IU13BMountPolicyStart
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

open IU13B1.RankClock

theorem first_node (del : Current.Delay M D S Γ Z) :
    M.mem (M.ordered (M.ordered M.empty M.empty) M.empty) Z :=
  del.read.mpr ⟨M.empty,M.laws.infinity.1.1,Calculus.empty_map M _,Calculus.empty_map M _,
    Calculus.empty_map M _,fun j _ je => (M.laws.empty_spec j je).elim⟩

theorem initial_formula (del : Current.Delay M D S Γ Z)
    (gm : M.Map g M.omega U) (slot : M.atPair g M.empty Z) (nu : M.atPair g M.one κ) :
    Current.NodeAt M M.empty M.empty M.empty g :=
  (Current.node_iff (Calculus.empty_map M Γ) gm (show NativeRule6Tuple M Z M.empty M.empty κ g
    from ⟨slot,fun j _ je => (M.laws.empty_spec j je).elim,nu⟩)).mpr (first_node del)

theorem first_tokens {Free Sat mark Lang Bank : M.obj}
    (del : Current.Delay M D S Γ Z)
    (gm : M.Map g M.omega U) (slot : M.atPair g M.empty Z) (nu : M.atPair g M.one κ)
    (auth : ∀ u s t, b.node u s t ↔ ActualPayloadNode M Payload Marks u s t)
    (mc : M.atPair Marks (M.ordered M.empty M.empty) mark)
    (free : Rule5FreeInPrefix M Free mark M.two)
    (eval : M.atPair Sat mark g ↔ Current.NodeAt M M.empty M.empty M.empty g)
    (truth : ∀ d, M.mem d δ → typeTruth M (M.app Lang d) Sat g (M.app Bank d))
    (tokens : ∀ ζ, M.mem ζ δ → ∃ d u, M.mem ζ d ∧ M.mem d δ ∧ M.mem u b.types ∧
      M.atPair b.domain u d ∧ M.atPair b.arity u M.two ∧ M.mem u b.elastic ∧ M.mem u b.root ∧
      M.mem mark (M.app Lang d) ∧
      (∀ c, M.mem c (M.app Payload u) ↔ M.mem c (M.app Bank d) ∧ Rule5FreeInPrefix M Free c M.two)) :
    Roots M b δ := by
  intro ζ zd
  obtain ⟨d,u,zd',dd,ut,dom,ar,el,rt,cm,pay⟩ := tokens ζ zd
  exact ⟨d,u,zd',dd,ut,dom,ar,el,rt,(auth _ _ _).mpr
    ⟨mark,mc,(pay _).mpr ⟨(truth _ dd _).mpr ⟨cm,eval.mpr (initial_formula del gm slot nu)⟩,free⟩⟩⟩

end Policies
end Arena
end IU13B1.Neeman
