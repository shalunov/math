import IU13BNativeRule5CollapseElementary

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- The constant graph of this very quotient collapse is the elementary
composite. Both the elementary witness and its rank bound are obtained
before its scoped interpretation is used. -/
theorem Scope.short_embedding_of_factor {δ H U τ A j P Z G T C f : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H) (tu : V.isTrans U)
    (incl : V.sub (V.app H δ) U) (ar : V.mem A (V.app H δ)) (tr : V.mem T (V.app H δ))
    (e : RangeIso V Z T G) (pre : Elementary V A Z f)
    (read : ∀ x, V.mem x A → V.app f x = V.app j x)
    (constants : ∀ x, V.mem x A → ∀ y,
      Scope.ConstantValue V U τ P C x y ↔ y = V.app G (V.app j x)) :
    Scope.ShortEmbedding V U V.omega τ A T P C := by
  obtain ⟨g,eg,image⟩ :=
    original_elementary_after_target_iso pre e.map e.inj e.onto e.mem
  refine ⟨g,incl _ (rank_map_mem d h ar tr eg.1),
    Scope.elementary_at_of_elementary d h tu incl ar tr eg,?_⟩
  intro x xa y _
  rw [constants _ xa _,← read _ xa,← image _ xa]
  exact ⟨fun xy => (map_at eg.1 xy).symm,fun eq => eq.symm ▸ (eg.1.2 _ xa).2⟩

/-- Keep the actual factor, transitive collapse, and all constant
representatives synchronized on a single new collapse graph C. -/
theorem QuotientValues.collapse_short {δ H U τ α A E j P Z c G T f : V.obj}
    (qv : QuotientValues V U τ α A E j P Z c)
    (cmp : QuotientComparison V U τ E P c)
    (d : Inaccessible V δ) (h : levels V δ H) (tu : V.isTrans U) (incl : V.sub (V.app H δ) U)
    (ar : V.mem A (V.app H δ)) (pr : V.mem P (V.app H δ)) (e : RangeIso V Z T G)
    (pre : Elementary V A Z f) (read : ∀ x, V.mem x A → V.app f x = V.app j x) :
    ∃ C, V.mem T (V.app H δ) ∧ V.mem C (V.app H δ) ∧ V.mem T U ∧ V.mem C U ∧
      Scope.Collapse V U V.empty V.one V.two τ A α E P T C ∧
      Scope.ShortEmbedding V U V.omega τ A T P C ∧
      (∀ p, V.mem p P → V.app C p = V.app G (V.app c p)) ∧
      (∀ x y, Scope.ConstantValue V U τ P c x y →
        Scope.ConstantValue V U τ P C x (V.app G y)) ∧
      (∀ x, V.mem x A → ∀ y, Scope.ConstantValue V U τ P C x y ↔ y = V.app G (V.app j x)) := by
  obtain ⟨C,tr,cr,tU,cU,col,image,lift,constants⟩ := qv.collapse cmp d h incl pr e
  exact ⟨C,tr,cr,tU,cU,col,
    Scope.short_embedding_of_factor d h tu incl ar tr e pre read constants,image,lift,constants⟩

end IU13B1.RankClock.Rule5
