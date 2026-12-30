import IU13BMountCurrentCollected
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
open IU13B1.RankClock IU13B1.NativeGstar
namespace Current
variable {Clock Γ k i j m β s u v q e Z Y L N α γ b τ φ σ θ χ : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 42000000
variable {X V O J μ I E G c h₀ T₀ p₀ s' t' u' k' m' g' : M.obj}
open IU13B2.Dyadic.InternalTree

/-- Neeman 5.19–5.21, after the legal diagram has been constructed.
The same model supplies both the branch and the two unions of its images. -/
theorem copied_play {Pay : M.obj → M.obj → Prop}
    (tree : OriginalTreeDiagram M L O J F)
    (copy : SameModelCopiedBranch M L O J E π Q U)
    (ty : M.isTrans Q) (rows : OddRows M L O J I W G T₀ p₀)
    (drop : EvenDrop M L O J I R)
    (typed : Shaped M Γ (M.app π T₀))
    (game : Contest M Clock Γ (M.app π T₀) Pay)
    (tape : Read M Clock (M.app π p₀) l r) (rl : real M l) (rr : real M r) :
    (∃ t f, Through M Γ (M.app π T₀) (M.app π p₀) t f) ∧ Pay l r := by
  obtain ⟨P,C,V,m⟩ := walk tree copy
  obtain ⟨X,ch⟩ := m.collect rows ty drop typed
  exact ⟨ch.through game tape.1,ch.won game tape rl rr⟩

theorem from_old_steps {Pay : M.obj → M.obj → Prop} {V₀ : ZFCModel.{0}}
    {L₀ O₀ J₀ F₀ U₀ A₀ I₀ : V₀.obj} (ι : Inclusion V₀ M)
    (tree : OriginalTreeDiagram V₀ L₀ O₀ J₀ F₀)
    (forward : ∀ i j, V₀.atPair O₀ i j → V₀.mem i j)
    (trans : ∀ i j k, V₀.atPair O₀ i j → V₀.atPair O₀ j k → V₀.atPair O₀ i k)
    (lm : V₀.Map L₀ V₀.omega U₀) (bd : ∀ i, V₀.mem i V₀.omega → V₀.sub (V₀.app L₀ i) A₀)
    (root : Elementary M (ι.j (V₀.app L₀ V₀.empty)) Q π)
    (start : V₀.mem V₀.empty I₀) (sub : V₀.sub I₀ V₀.omega)
    (play : RankSets.NominalOldPlay ι L₀ O₀ J₀ I₀ π Q)
    (em : ∀ i, M.mem i M.omega → ∃ q, M.atPair E i q ∧ M.Map q M.omega (M.app (ι.j L₀) i))
    (ef : ∀ i a b, M.atPair E i a → M.atPair E i b → a = b)
    (edom : ∀ i a, M.atPair E i a → M.mem i M.omega)
    (ty : M.isTrans Q) (rows : OddRows M (ι.j L₀) (ι.j O₀) (ι.j J₀) I W G T₀ p₀)
    (drop : EvenDrop M (ι.j L₀) (ι.j O₀) (ι.j J₀) I R)
    (typed : Shaped M Γ (M.app π T₀))
    (game : Contest M Clock Γ (M.app π T₀) Pay)
    (tape : Read M Clock (M.app π p₀) l r) (rl : real M l) (rr : real M r) :
    (∃ t f, Through M Γ (M.app π T₀) (M.app π p₀) t f) ∧ Pay l r := by
  have cp := RankSets.actual_aligned_receiving_branch ι tree forward trans lm bd root start sub play em ef edom
  exact copied_play (actual_inclusion_original_tree ι tree lm trans) cp ty rows drop typed game tape rl rr

end Current
end Arena
end IU13B1.Neeman
