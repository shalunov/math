import RelayAlignedHistoryNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {V M : ZFCModel.{0}}

/-- Literal input for the original history. The two rank maps agree
on the old unary tests. The history supplies just the values on the
root and its successive support generators. There is no outgoing chart
or agreement assumption on the whole current stage. -/
def NominalHistoryPlay (e : Inclusion V M) (L O J I : V.obj) (π Q : M.obj) :=
  ∀ i, V.mem i I → ∀ c, CopyPosition M (e.j L) (e.j O) (e.j J) π Q (e.j i) c →
    ∃ t f, V.mem t I ∧ V.atPair O i t ∧ StageArrow V J i t f ∧
      ∃ δ W H κ ℓ θ R Y j B K Z V₀ E₁ E₂ G W₀ q,
        NominalIssuer V δ W H κ ℓ θ (V.app L i) R Y j ∧
        NominalShortEdge V κ ℓ (V.app L i) j B K Z V₀ E₁ E₂ G W₀ q (V.app L t) f ∧
        ∃ X Y' p l, Elementary M X Y' p ∧ M.isTrans X ∧ M.isTrans Y' ∧
          M.sub (e.j (V.app W δ)) X ∧ M.atPair p (e.j (V.app L i)) Q ∧
          Elementary M (e.j Y) Y' l ∧
          (∀ u, V.sub u K → M.app p (e.j u) = M.app l (e.j (V.app j u))) ∧
          NominalHistory e L O J I i π c p

theorem actual_aligned_history_play {L O J F U I : V.obj} {π Q : M.obj}
    (e : Inclusion V M) (orig : OriginalTreeDiagram V L O J F)
    (forward : ∀ i j, V.atPair O i j → V.mem i j)
    (trans : ∀ i j k, V.atPair O i j → V.atPair O j k → V.atPair O i k)
    (lm : V.Map L V.omega U) (sub : V.sub I V.omega)
    (root : M.Map π (e.j (V.app L V.empty)) Q)
    (play : NominalHistoryPlay e L O J I π Q) :
    NominalOldPlay e L O J I π Q := by
  intro i ii c pos
  obtain ⟨t,f,ti,it,ff,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,a,_,_,p,_,el,tx,ty,inc,aq,le,
    low,hist⟩ := play _ ii _ pos
  have iw := sub _ ii
  have tw := sub _ ti
  have fm := (orig.admissible _ _ _ iw tw (.inr it) ff).1
  obtain ⟨r,read⟩ := actual_aligned_relabel e w (orig.ranks _ iw) (orig.ranks _ tw) fm a le ty low
  have restrict := actual_aligned_history e orig forward trans lm sub ii root pos el tx ty aq hist
  exact ⟨t,f,ti,it,ff,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,a,_,_,p,r,el,tx,ty,inc,aq,restrict,read⟩

/-- The actual membership ranking is excluded without any enumeration
of the original stages. -/
theorem actual_aligned_history_no_rank {L O J F U A I : V.obj} {π Q : M.obj}
    (e : Inclusion V M) (orig : OriginalTreeDiagram V L O J F)
    (forward : ∀ i j, V.atPair O i j → V.mem i j)
    (trans : ∀ i j k, V.atPair O i j → V.atPair O j k → V.atPair O i k)
    (lm : V.Map L V.omega U) (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) A)
    (root : Elementary M (e.j (V.app L V.empty)) Q π)
    (start : V.mem V.empty I) (sub : V.sub I V.omega)
    (play : NominalHistoryPlay e L O J I π Q) :
    ¬ CopyPositionRank M (e.j L) (e.j O) (e.j J) π Q :=
  actual_aligned_no_rank e orig trans lm bd root start sub
    (actual_aligned_history_play e orig forward trans lm sub root.1 play)

end IU13B2.Dyadic.InternalTree.Loom.RankSets
