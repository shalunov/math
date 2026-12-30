import SharpActualEMBoundedInput
import SharpActualEMTupleStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B γ x α β X R f T u w : V.obj} {P J : V.obj → Prop}

/-- Both comparisons are at the actual marked cuts. A step changes
only one tuple coordinate, with no restriction on the internal length. -/
def sharpEMSliceSteps (V : ZFCModel.{0}) (B : V.obj) (P : V.obj → Prop) : Prop :=
  (∀ i j, P i → P j → V.mem i j → sharpEMSliceMatch V B i j) ∧
  ∀ j, P j → ∀ U O C E S, sharpEMCutFrame V B j U O C E S →
    sharpEMFrameStep V B U C S (fun i => P i ∧ V.mem i j)

theorem sharp_actual_em_compatibility_iff (og : V.Ordinal γ) (bg : V.sub B γ)
    (ord : ∀ i, P i → V.Ordinal i ∧ V.mem γ i ∧ ¬ ∃ z, V.mem z i ∧ i = V.succ z) :
    sharpEMCompatibility V B P ↔ sharpEMSliceSteps V B P := by
  have step (j U C S : V.obj) :=
    sharp_actual_em_tuple_steps (U := U) (C := C) (S := S) (J := fun i => P i ∧ V.mem i j) og bg
      (fun i pi => ⟨(ord _ pi.1).1,(ord _ pi.1).2.1⟩)
  constructor
  · rintro ⟨full,good⟩
    refine ⟨?_,fun j pj U O C E S f => (step j U C S).mp (good j pj U O C E S f)⟩
    intro i j pi pj ij
    obtain ⟨_,_,_,_,_,f⟩ := sharp_actual_em_cut_at B (ord _ pi).1
    obtain ⟨_,_,_,_,_,g⟩ := sharp_actual_em_cut_at B (ord _ pj).1
    exact (sharp_actual_em_slice_limit f g ij (ord _ pi).2.2).mpr
      (full i j pi pj ij _ _ _ _ _ _ _ _ _ _ f g)
  · rintro ⟨slices,one⟩
    exact ⟨fun i j pi pj ij _ _ _ _ _ _ _ _ _ _ f g =>
      (sharp_actual_em_slice_limit f g ij (ord _ pi).2.2).mp (slices i j pi pj ij),
      fun j pj U O C E S f => (step j U C S).mpr (one j pj U O C E S f)⟩

/-- Recover the exact check for the original mark, using injectivity
of the ordered pair in the validator. -/
theorem sharp_actual_em_coded_iff (nb : ¬ sharpEMBoundedMark V x)
    (mark : Marked V α X R β f B T u x) :
    sharpEMValidator.holds V.mem (push x (V.env (V.ordered B w))) ↔ sharpEMCheck V B w := by
  refine ⟨fun h => ?_,sharp_actual_em_validator_coded nb mark⟩
  rcases (sharp_actual_em_validation V x _).mp h with ⟨b,_⟩|⟨_,_,_,e,_,accepted⟩
  · exact (nb b).elim
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  exact accepted

/-- Every candidate carries these facts before either remaining test. -/
structure SharpEMCandidateFacts (V : ZFCModel.{0}) (B γ w : V.obj) : Prop where
  bound : V.Ordinal γ
  mark : V.sub B γ
  points : ∀ i, sharpEMWordPoint V B w i →
    V.Ordinal i ∧ V.mem γ i ∧ ¬ ∃ z, V.mem z i ∧ i = V.succ z
  blocks : longBlocks V (sharpEMWordPoint V B w)

theorem SharpEMCandidateFacts.check (h : SharpEMCandidateFacts V B γ w) :
    sharpEMCheck V B w ↔ sharpEMSliceSteps V B (sharpEMWordPoint V B w) :=
  Iff.trans (show sharpEMCheck V B w ↔ sharpEMCompatibility V B (sharpEMWordPoint V B w)
    from ⟨fun ok => ok.2.2,fun ok => ⟨⟨γ,h.bound,h.mark,h.points⟩,h.blocks,ok⟩⟩)
    (sharp_actual_em_compatibility_iff h.bound h.mark h.points)

/-- For each prescribed earlier marked level one can simultaneously
compare all assignments into it, for all codes, inside a subclass with
blocks of every ordinal length. The subclass may depend on the level. -/
theorem SharpEMCandidateFacts.refine (h : SharpEMCandidateFacts V B γ w)
    {b K : V.obj} (ob : V.Ordinal b) (level : relativeLast V (sharpMarkedDefBase V B) b K) :
    ∃ d, longBlocks V (fun j => sharpEMWordPoint V B w j ∧ sharpEMCutSlice V B K j d) ∧
      ∀ i j U O C E S W Q D F T,
        sharpEMCutSlice V B K i d → sharpEMCutSlice V B K j d →
        sharpEMCutFrame V B i U O C E S → sharpEMCutFrame V B j W Q D F T →
        ∀ c a, V.mem c C → V.Map a V.omega K → (V.atPair S c a ↔ V.atPair T c a) :=
  sharp_actual_em_common_slice (P := sharpEMWordPoint) sharp_actual_em_uniform_word_point
    (fun _ p => (h.points _ p).1) h.blocks ob level

/-- A single statement with precisely the receiver inputs. This constructs
the addresses and reduces acceptance. It does not assert acceptance. -/
theorem sharp_actual_em_receiver_candidate
    (mark : Marked V α X R β f B T u x)
    (hx : sharpLiteralConstructible V B x)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β) :
    ∃ A γ σ τ L D y, let w := sharpEMWordWitness V γ σ τ L D
      let P := sharpEMWordPoint V A w
      ((sharpEMBoundedMark V x ∧ A = x ∧ y = w ∧ σ = τ ∧ L = D) ∨
       (¬ sharpEMBoundedMark V x ∧ A = B ∧ y = V.ordered B w ∧ sharpEMCodes V B x)) ∧
      V.sub β γ ∧ SharpEMCandidateFacts V A γ w ∧
      (∃ i a W U g Fixed Key Words Z I Y, J i ∧ J a ∧ P i ∧
        sharpEMWordRows V A γ σ τ L D i a W U g Fixed Key Words Z I Y) ∧
      (sharpEMValidator.holds V.mem (push x (V.env y)) ↔ sharpEMSliceSteps V A P) := by
  by_cases bx : sharpEMBoundedMark V x
  · obtain ⟨γ,σ,L,og,xg,bb,⟨i,a,W,g,Fixed,Key,Words,Z,I,Y,ji,ja,_,pi,rows,_⟩,
      points,blocks,_⟩ := sharp_actual_em_bounded_input mark hx tail bx
    have h : SharpEMCandidateFacts V x γ (sharpEMWordWitness V γ σ σ L L) := ⟨og,xg,points,blocks⟩
    exact ⟨x,γ,σ,σ,L,L,_,.inl ⟨bx,rfl,rfl,rfl,rfl⟩,bb,h,
      ⟨i,a,W,W,g,Fixed,Key,Words,Z,I,Y,ji,ja,pi,rows⟩,(sharp_actual_em_validator_bounded bx).trans h.check⟩
  · obtain ⟨γ,σ,τ,L,D,og,bg,bb,_,⟨_,i,a,W,U,g,Fixed,Key,Words,Z,I,Y,_,ji,ja,pi,_,_,rows,_⟩,
      points,blocks,_⟩ := sharp_actual_em_marked_candidate mark hx tail
    have h : SharpEMCandidateFacts V B γ (sharpEMWordWitness V γ σ τ L D) :=
      ⟨og,bg,fun r pr => ⟨(points r pr).1,(points r pr).2.1,(points r pr).2.2.1⟩,blocks⟩
    exact ⟨B,γ,σ,τ,L,D,_,.inr ⟨bx,rfl,rfl,sharp_actual_em_marked_codes mark⟩,bb,h,
      ⟨i,a,W,U,g,Fixed,Key,Words,Z,I,Y,ji,ja,pi,rows⟩,(sharp_actual_em_coded_iff bx mark).trans h.check⟩
end IU13B2.Dyadic.InternalTree.Loom
