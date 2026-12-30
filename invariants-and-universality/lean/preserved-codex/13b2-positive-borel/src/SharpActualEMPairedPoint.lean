import SharpActualEMForcingType
import SharpActualEMPointPool
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

theorem sharp_actual_em_uniform_constructible (b x : Nat) :
    sharpEMUniform (fun V s => sharpLiteralConstructible V (s b) (s x)) := by
  have h : sharpEMUniform (fun V s =>
      ∃ a U O, (V.Ordinal a ∧ sharpEMCanonicalAt V (s b) a U O) ∧ V.mem (s x) U) := by
    repeat first | apply sharpEMUniform.canonicalAt | apply sharpEMUniform.atom
                 | apply sharpEMUniform.both | apply sharpEMUniform.some
  apply h.congr
  intro V s
  constructor
  · rintro ⟨a,U,_,⟨oa,F,_,t,rfl,_,_⟩,xu⟩
    refine ⟨_,_,oa,⟨F,t.levels,?_⟩,xu⟩
    obtain ⟨_,_,rfl,fm,_⟩ := t.levels
    exact (fm.2 _ ((V.mem_succ _ _).mpr (.inr rfl))).2
  · rintro ⟨a,U,oa,last,xu⟩
    obtain ⟨O,o,_⟩ := sharp_actual_em_canonical_at oa last
    exact ⟨a,U,O,⟨oa,o⟩,xu⟩

/-- The two structures have the same ordinal height, assignment
and mark. W is the canonical marked level. U is only required to
be a transitive substructure of the literal class of that height.
Its elementarity at an original forcing cut is proved separately. -/
def sharpEMPairedRows (V : ZFCModel.{0}) (B γ σ τ i a W U g : V.obj) : Prop :=
  V.Ordinal γ ∧ V.sub B γ ∧
  (∃ O C E S, sharpEMCutFrame V B a W O C E S ∧
    sharpEMPointAssignment V B γ W i g ∧ typeTruth V C S g σ) ∧
  (V.isTrans U ∧ V.mem B U ∧
    (∀ x, V.Ordinal x → (V.mem x U ↔ V.mem x a)) ∧
    ∀ x, V.mem x U → sharpLiteralConstructible V B x) ∧
  ∃ C E S, sharpEMTicketFrame V B U C E S ∧
    sharpEMPointAssignment V B γ U i g ∧ typeTruth V C S g τ

def sharpEMPairedPoint (V : ZFCModel.{0}) (B w i : V.obj) : Prop :=
  ∃ γ d σ τ a W U g, w = V.ordered γ d ∧ d = V.ordered σ τ ∧
    sharpEMPairedRows V B γ σ τ i a W U g

theorem sharp_actual_em_uniform_paired_rows (b h s t i a w u g : Nat) :
    sharpEMUniform (fun V r =>
      sharpEMPairedRows V (r b) (r h) (r s) (r t) (r i) (r a) (r w) (r u) (r g)) := by
  unfold sharpEMPairedRows Sets.isTrans
  repeat first | apply sharp_actual_em_uniform_constructible
               | apply sharp_actual_em_uniform_cut_frame
               | apply sharpEMUniform.uni_em_ticket_frame_def
               | apply sharp_actual_em_uniform_point_assignment
               | apply sharp_actual_em_uniform_type_truth
               | apply sharpEMUniform.ordinal | apply sharpEMUniform.sub | apply sharpEMUniform.atom
               | apply sharpEMUniform.iff | apply sharpEMUniform.imp | apply sharpEMUniform.both
               | apply sharpEMUniform.some | apply sharpEMUniform.every

theorem sharp_actual_em_uniform_paired_point (b w i : Nat) :
    sharpEMUniform (fun V s => sharpEMPairedPoint V (s b) (s w) (s i)) := by
  unfold sharpEMPairedPoint
  repeat first | apply sharp_actual_em_uniform_paired_rows | apply sharpEMUniform.orderedEq
               | apply sharpEMUniform.both | apply sharpEMUniform.some

variable {V : ZFCModel.{0}} {B γ σ τ i a W U g : V.obj}

theorem sharp_actual_em_paired_rows_iff :
    sharpEMPairedPoint V B (V.ordered γ (V.ordered σ τ)) i ↔
      ∃ a W U g, sharpEMPairedRows V B γ σ τ i a W U g := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,e,f,p⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) f
    exact ⟨_,_,_,_,p⟩
  · rintro ⟨_,_,_,_,p⟩
    exact ⟨_,_,_,_,_,_,_,_,rfl,rfl,p⟩

theorem sharp_actual_em_paired_point_left
    (h : sharpEMPairedPoint V B (V.ordered γ (V.ordered σ τ)) i) :
    sharpEMPoint V B (V.ordered γ σ) i := by
  obtain ⟨_,_,_,_,og,bg,⟨_,_,_,_,f,r,t⟩,_⟩ := sharp_actual_em_paired_rows_iff.mp h
  exact ⟨_,_,_,_,_,_,_,_,_,rfl,og,bg,f.1,f.2,r,t⟩

theorem sharp_actual_em_paired_pool (V : ZFCModel.{0}) :
    ∃ D, ∀ B γ d i, sharpEMPairedPoint V B (V.ordered γ d) i → V.mem d D := by
  obtain ⟨D,pool⟩ := sharp_actual_em_type_pool V
  have pair (x y : V.obj) (hx : V.mem x D) (hy : V.mem y D) : V.mem (V.pair x y) (V.power D) := by
    apply (V.laws.power_spec _ _).mpr
    intro v hv
    rcases (V.laws.pair_spec _ _ _).mp hv with rfl|rfl
    · exact hx
    · exact hy
  refine ⟨V.power (V.power D),?_⟩
  rintro B γ d i ⟨_,_,σ,τ,_,_,_,_,e,rfl,_,_,⟨_,_,_,_,f,_,t⟩,_,_,_,_,q,_,r⟩
  have eq := (ordered_inj (M := V) e).2
  rw [eq]
  have hs := pool _ _ _ _ _ _ _ f.2 t
  have ht := pool _ _ _ _ _ _ _ q r
  apply (V.laws.power_spec _ _).mpr
  intro v hv
  rcases (V.laws.pair_spec _ _ _).mp hv with rfl|rfl
  · exact pair _ _ hs hs
  · exact pair _ _ hs ht

end IU13B2.Dyadic.InternalTree.Loom
