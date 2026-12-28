import RelayActualRankStageNative
import RelayActualFactorCollapseNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets

variable {M : ZFCModel.{0}}

/-- Actual evaluation of an original finite support in a two-sided copy
square: target-side seed and value, source-side representing function.
The equality is of literal internal ordered-pair records. -/
theorem finite_factor_copy_evaluation
    {X₀ Y₀ Y₁ j₀ j₁ p q f z u : M.obj}
    (e₀ : Elementary M X₀ Y₀ j₀)
    (eq : Elementary M Y₀ Y₁ q)
    (t₀ : M.isTrans Y₀) (t₁ : M.isTrans Y₁)
    (fx : M.mem f X₀) (zy : M.mem z Y₀)
    (eval : M.atPair (M.app j₀ f) z u)
    (square : M.app q (M.app j₀ f) = M.app j₁ (M.app p f)) :
    M.mem u Y₀ ∧
      M.atPair (M.app j₁ (M.app p f)) (M.app q z) (M.app q u) := by
  have gy := (e₀.1.2 _ fx).1
  have uy := Emb.edge_mem t₀ gy eval
  have original := (graphIn_iff t₀ gy zy uy).mpr eval
  have tied := (eq.transfer3 (graphIn_adm M 0 1 2 (by decide) (by decide) (by decide)) gy zy uy).mp original
  have copy := (graphIn_iff t₁ (eq.1.2 _ gy).1 (eq.1.2 _ zy).1 (eq.1.2 _ uy).1).mp tied
  exact ⟨uy,square ▸ copy⟩

/-- Any one represented finite factor value is sent to a genuine
target represented finite factor value, provided the exact exponent
and seed-tuple rosters of the proposed copy transfer. This is the
evaluation part of copy construction, not an iterability assumption. -/
theorem finite_factor_copy_value
    {X₀ Y₀ Y₁ j₀ j₁ p q G₀ G₁ ell₀ ell₁ A₀ A₁ u : M.obj}
    (e₀ : Elementary M X₀ Y₀ j₀)
    (eq : Elementary M Y₀ Y₁ q)
    (t₀ : M.isTrans Y₀) (t₁ : M.isTrans Y₁)
    (source : ∀ n z f, M.mem n M.omega → M.Map z n ell₀ →
      M.Map f (M.app G₀ n) A₀ → M.mem f X₀ ∧ M.mem z Y₀)
    (roster : ∀ n z f, M.mem n M.omega → M.Map z n ell₀ →
      M.Map f (M.app G₀ n) A₀ →
      M.Map (M.app q z) n ell₁ ∧ M.Map (M.app p f) (M.app G₁ n) A₁)
    (square : ∀ f, M.mem f X₀ → M.app q (M.app j₀ f) = M.app j₁ (M.app p f))
    (h : FiniteFactorValue M j₀ G₀ ell₀ A₀ u) :
    M.mem u Y₀ ∧ FiniteFactorValue M j₁ G₁ ell₁ A₁ (M.app q u) := by
  obtain ⟨n,z,f,nw,nz,gf,val⟩ := h
  obtain ⟨fx,zy⟩ := source n z f nw nz gf
  obtain ⟨qm,pm⟩ := roster n z f nw nz gf
  obtain ⟨uy,read⟩ := finite_factor_copy_evaluation e₀ eq t₀ t₁ fx zy val (square _ fx)
  exact ⟨uy,n,_,_,nw,qm,pm,read⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
