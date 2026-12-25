import IUPrintedCentralDeletionExtension1591

/-! A common Borel table for an arbitrary standard Borel palette. Each
block label stores both a distinct tag and one key for each coordinate. -/
namespace Blocks
open Cardinal InvariantsUniversality.KunenBorel
open InvariantsUniversality.Deletion.BorelWordTests
open InvariantsUniversality.Deletion.EquationalGroups

theorem borel_common_cover {X : Type} [Nonempty X] [MeasurableSpace X]
    [StandardBorelSpace X] (n : ℕ) (hK : Kunen ℝ) :
    ∃ H : (Fin (n+1) → ℝ) → X, Measurable H ∧
      ∀ (A : Type), #A ≤ continuum → ∀ F : (Fin (n+1) → A) → X,
        ∃ e : A ↪ ℝ, ∀ v, H (e ∘ v) = F v := by
  obtain ⟨R,hR,hD⟩ := kunen_single_decoder ℝ hK
  obtain ⟨eC⟩ := (le_def _ _).mp (cantor_cardinal.trans_le mk_real.ge)
  have dec := decoder_restrict hD eC
  let c := standardBorelReadBack X
  let q : ℝ ≃ᵐ (ℝ × (Fin (n+1) → Cantor)) :=
    PolishSpace.measurableEquivOfNotCountable not_countable not_countable
  let key : (Fin (n+1) → ℝ) → Fin (n+1) → Cantor := fun v i => (q (v i)).2 i
  have mk : Measurable key := Measurable.of_eval fun i =>
    (measurable_pi_apply i).comp (q.measurable.snd.comp (measurable_pi_apply i))
  let H := c.decode ∘ finiteCantorTensor R n ∘ key
  refine ⟨H,c.decode_measurable.comp ((finiteCantorTensor_measurable R hR n).comp mk),?_⟩
  intro A ha F
  obtain ⟨tag⟩ := (le_def _ _).mp (ha.trans_eq mk_real.symm)
  obtain ⟨l,hl⟩ := finiteCantorTensor_factors dec ha n (c.encode ∘ F)
  let e : A ↪ ℝ := ⟨fun x => q.symm (tag x, fun i => l i x),
    fun _ _ h => tag.injective (congrArg Prod.fst (q.symm.injective h))⟩
  refine ⟨e, fun v => ?_⟩
  have read : key (e ∘ v) = fun i => l i (v i) := by
    funext i
    change (q (q.symm (tag (v i), fun j => l j (v i)))).2 i = _
    rw [q.apply_symm_apply]
  change c.decode (finiteCantorTensor R n (key (e ∘ v))) = _
  rw [read,hl]
  exact c.reads _

end Blocks
