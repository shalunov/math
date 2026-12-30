import SharpActualEMUniformGood
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Slots zero and one name the mark and its bound. Starting at slot
two the assignment gives a strictly increasing sequence of ordinals.
The tail quantifiers use the model's entire omega. -/
def sharpEMPointAssignment (V : ZFCModel.{0}) (B γ U i g : V.obj) : Prop :=
  V.Map g V.omega U ∧
  V.atPair g V.empty B ∧ V.atPair g (sharpTag V 1) γ ∧ V.atPair g (sharpTag V 2) i ∧
  (∀ n u, V.mem n V.omega → ¬ V.mem n (sharpTag V 2) → V.atPair g n u →
    V.Ordinal u ∧ V.mem γ u) ∧
  ∀ n m u v, V.mem n V.omega → V.mem m V.omega →
    ¬ V.mem n (sharpTag V 2) → ¬ V.mem m (sharpTag V 2) → V.mem n m →
    V.atPair g n u → V.atPair g m v → V.mem u v

/-- The candidate class read from one set-coded pair of a bound and
a literal type. A point is witnessed at some actual marked cap. -/
def sharpEMPoint (V : ZFCModel.{0}) (B w i : V.obj) : Prop :=
  ∃ γ σ a U O C E S g, w = V.ordered γ σ ∧ V.Ordinal γ ∧ V.sub B γ ∧
    (V.Ordinal a ∧ sharpEMCanonicalAt V B a U O) ∧ sharpEMTicketFrame V B U C E S ∧
    sharpEMPointAssignment V B γ U i g ∧ typeTruth V C S g σ

theorem sharp_actual_em_uniform_point_assignment (B γ U i g : Nat) :
    sharpEMUniform (fun V s => sharpEMPointAssignment V (s B) (s γ) (s U) (s i) (s g)) := by
  have d : sharpEMUniform (fun V s => ∃ w z one two,
      w = V.omega ∧ z = V.empty ∧ one = sharpTag V 1 ∧ two = sharpTag V 2 ∧
      V.Map (s g) w (s U) ∧ V.atPair (s g) z (s B) ∧ V.atPair (s g) one (s γ) ∧
      V.atPair (s g) two (s i) ∧
      (∀ n u, V.mem n w → ¬ V.mem n two → V.atPair (s g) n u → V.Ordinal u ∧ V.mem (s γ) u) ∧
      ∀ n m u v, V.mem n w → V.mem m w → ¬ V.mem n two → ¬ V.mem m two → V.mem n m →
        V.atPair (s g) n u → V.atPair (s g) m v → V.mem u v) := by
    repeat first | apply sharpEMUniform.uni_em_ticket_omega_def
                 | apply sharpEMUniform.uni_em_ticket_zero_def
                 | apply sharpEMUniform.uni_em_ticket_tag_def
                 | apply sharpEMUniform.ordinal | apply sharpEMUniform.graph
                 | apply sharpEMUniform.atom | apply sharpEMUniform.atPair
                 | apply sharpEMUniform.both | apply sharpEMUniform.neg
                 | apply sharpEMUniform.imp | apply sharpEMUniform.some | apply sharpEMUniform.every
  exact d.congr fun _ _ => ⟨fun ⟨_,_,_,_,rfl,rfl,rfl,rfl,h⟩ => h,
    fun h => ⟨_,_,_,_,rfl,rfl,rfl,rfl,h⟩⟩

theorem sharp_actual_em_uniform_type_truth (C S g σ : Nat) :
    sharpEMUniform (fun V s => typeTruth V (s C) (s S) (s g) (s σ)) := by
  unfold typeTruth
  apply sharpEMUniform.every
  exact (sharpEMUniform.atom 0 (σ+1)).iff ((sharpEMUniform.atom 0 (C+1)).both
    (sharpEMUniform.atPair (S+1) 0 (g+1)))

theorem sharp_actual_em_uniform_point (x w i : Nat) :
    sharpEMUniform (fun V s => sharpEMPoint V (s x) (s w) (s i)) := by
  unfold sharpEMPoint
  repeat first | apply sharpEMUniform.canonicalAt | apply sharpEMUniform.uni_em_ticket_frame_def
               | apply sharp_actual_em_uniform_point_assignment | apply sharp_actual_em_uniform_type_truth
               | apply sharpEMUniform.ordinal | apply sharpEMUniform.orderedEq | apply sharpEMUniform.sub
               | apply sharpEMUniform.both | apply sharpEMUniform.some

variable {V : ZFCModel.{0}} {B w γ i U g : V.obj}

theorem sharp_actual_em_point_above (h : sharpEMPoint V B (V.ordered γ w) i) :
    V.Ordinal γ ∧ V.sub B γ ∧ V.Ordinal i ∧ V.mem γ i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,eq,og,bg,_,_,a,_⟩ := h
  obtain ⟨rfl,_⟩ := ordered_inj (M := V) eq
  exact ⟨og,bg,a.2.2.2.2.1 _ _ (emCompiler_sharp_tag_natural V 2)
    (IU16410.not_self V _) a.2.2.2.1⟩

end IU13B2.Dyadic.InternalTree.Loom
