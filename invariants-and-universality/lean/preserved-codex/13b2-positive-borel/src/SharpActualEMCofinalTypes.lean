import SharpActualEMPairedRows
import SharpActualEMPigeonhole
import SharpActualEMUnbounded
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B γ σ τ i a W U g : V.obj} {J : V.obj → Prop}

theorem sharp_actual_em_paired_blocks_bound (V : ZFCModel.{0}) (B γ : V.obj) :
    ∃ k, V.Ordinal k ∧ ∀ σ τ i,
      sharpEMPairedPoint V B (V.ordered γ (V.ordered σ τ)) i → V.mem k i →
      longBlocks V (sharpEMPairedPoint V B (V.ordered γ (V.ordered σ τ))) := by
  obtain ⟨D,pool⟩ := sharp_actual_em_paired_pool V
  let P (d i : V.obj) := sharpEMPairedPoint V B (V.ordered γ d) i
  have pd : ∃ (φ : Formula) (s : Nat → V.obj), ∀ d i,
      φ.holds V.mem (push i (push d s)) ↔ P d i := by
    have f : sharpEMUniform (fun M r =>
        ∃ w, w = M.ordered (r 3) (r 1) ∧ sharpEMPairedPoint M (r 2) w (r 0)) := by
      apply sharpEMUniform.some
      exact (sharpEMUniform.orderedEq 0 4 2).both (sharp_actual_em_uniform_paired_point 3 0 1)
    obtain ⟨φ,sat⟩ := f
    refine ⟨φ,push B (V.env γ),fun d i =>
      (sat V (push i (push d (push B (V.env γ))))).trans ?_⟩
    exact ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩
  obtain ⟨k,ok,unb⟩ := sharp_actual_em_pigeonhole_bound D pd
  refine ⟨k,ok,fun σ τ i pi ki => ?_⟩
  have ord (j : V.obj) (h : sharpEMPairedPoint V B (V.ordered γ (V.ordered σ τ)) j) :=
    (sharp_actual_em_point_above (sharp_actual_em_paired_point_left h)).2.2.1
  refine sharp_actual_em_unbounded_blocks_two B (V.ordered γ (V.ordered σ τ))
    (P := sharpEMPairedPoint V) ?_ (fun _ => Iff.rfl) ord
    (unb _ i (pool _ _ _ _ pi) pi (ord _ pi) ki)
  intro b w j
  obtain ⟨φ,sat⟩ := sharp_actual_em_uniform_paired_point b w j
  exact ⟨φ,sat V⟩

/-- A single pair of literal types works for blocks of every ordinal
length. The distinguished original realization uses an actual image
cut. All realizations use the same internal assignment on both sides. -/
theorem sharp_actual_em_cofinal_types (og : V.Ordinal γ) (bg : V.sub B γ)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) γ) :
    ∃ σ τ j i a W U g, J j ∧ J i ∧ J a ∧ V.mem j i ∧
      imageCut V (sharpLiteralConstructible V B) (fun z => z = B) a U ∧
      sharpEMPairedRows V B γ σ τ i a W U g ∧
      longBlocks V (sharpEMPairedPoint V B (V.ordered γ (V.ordered σ τ))) ∧
      (∀ r, sharpEMPoint V B (V.ordered γ σ) r →
        V.Ordinal r ∧ V.mem γ r ∧ ¬ ∃ z, V.mem z r ∧ r = V.succ z) ∧
      ∀ r a' W' U' g', sharpEMPairedRows V B γ σ τ r a' W' U' g' →
        ∀ t, sharpEMSequence V J j t → ∀ p : Formula,
          sharpClassSat V.mem (fun z => V.mem z U') (sharpExternalEnv V g') p ↔
            sharpClassSat V.mem (sharpLiteralConstructible V B) (push B (push γ t)) p := by
  obtain ⟨k,ok,bound⟩ := sharp_actual_em_paired_blocks_bound V B γ
  obtain ⟨j,a,U,C,E,S,g,τ,i,kj,ji,ji',assn,_,jj,ja,_,cut,frame,_,ty,seq,_⟩ :=
    sharp_actual_em_forcing_type_above og tail k ok
  obtain ⟨W,σ,pair⟩ := sharp_actual_em_paired_original og bg (tail.ord _ ja).1
    (tail.ord _ ja).2 cut frame assn ty
  have hp := sharp_actual_em_paired_rows_iff.mpr ⟨a,W,U,g,pair⟩
  have blocks := bound _ _ _ hp ((tail.ord _ ji).1.1 _ ji' _ kj)
  refine ⟨σ,τ,j,i,a,W,U,g,jj,ji,ja,ji',cut,pair,blocks,?_,fun _ _ _ _ _ h =>
    sharp_actual_em_paired_tail tail jj cut seq pair h⟩
  intro r hr
  obtain ⟨_,_,orr,gr⟩ := sharp_actual_em_point_above hr
  exact ⟨orr,gr,sharp_actual_em_point_limit (sharp_actual_em_paired_point_left hp) hr
    (sharp_actual_em_forcing_tail_limit bg tail ji)⟩

/-- This supplies the first two tail clauses for a projected
actual witness, with no assumed grammar, cutoff, or order. -/
theorem sharp_actual_em_cofinal_candidate (og : V.Ordinal γ) (bg : V.sub B γ)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) γ) :
    ∃ σ, (∃ i, J i ∧ sharpEMPoint V B (V.ordered γ σ) i) ∧
      (∀ i, sharpEMPoint V B (V.ordered γ σ) i →
        V.Ordinal i ∧ V.mem γ i ∧ ¬ ∃ k, V.mem k i ∧ i = V.succ k) ∧
      longBlocks V (sharpEMPoint V B (V.ordered γ σ)) := by
  obtain ⟨σ,τ,_,i,_,_,_,_,_,ji,_,_,_,pair,blocks,limits,_⟩ := sharp_actual_em_cofinal_types og bg tail
  have h := sharp_actual_em_paired_rows_iff.mpr ⟨_,_,_,_,pair⟩
  refine ⟨σ,⟨i,ji,sharp_actual_em_paired_point_left h⟩,limits,fun d k od ok => ?_⟩
  obtain ⟨F,X,fm,b,inc⟩ := blocks d k od ok
  exact ⟨F,X,fm,fun j jd => ⟨sharp_actual_em_paired_point_left (b j jd).1,(b j jd).2⟩,inc⟩

end IU13B2.Dyadic.InternalTree.Loom
