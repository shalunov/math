import MBV.Capped
import MBV.NamedUniversal
import MBV.GlobalCover

/-! Degree bounds and induced embeddings of actual graph names. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name

variable {P : Type u} [Preorder P] {r : Cardinal.{u}}
local notation "V" => DeltaCount.Stage r
local notation "L" => (ordLabel (Cardinal.ord r))
local notation "B" => PosetRO P
local notation "N" => Name B

/-- A graph name with a degree bound on its current Boolean context. -/
def CapName (l : Levels r) (X : N) (c : B) : Prop :=
  GraphAt L c X ∧ ∃ G : BooleanSimpleGraph B V, Capped l G ∧
    ∀ x y, c ⊓ G.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) X

/-- The normalized representative, empty outside the context, satisfies
the same degree bound. The original name equals its graph there. -/
theorem CapName.normalized {l : Levels r} {X : N} {c : B} (h : CapName l X c) :
    ∃ G : BooleanSimpleGraph B V, Capped l G ∧ c ≤ beq X (G.readGraph L) ∧
      ∀ x y, G.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) X := by
  obtain ⟨hX,H,⟨tag,port,ht,hd,hc⟩,hh⟩ := h
  obtain ⟨G,he,hg⟩ := normalizeActualGraph_in_context L X c hX.dom hX.symm hX.loopless
  refine ⟨G,⟨tag,port,ht,hd,?_⟩,he,hg⟩
  intro x y i
  rw [hg,← hh]
  exact (inf_le_inf le_rfl inf_le_right).trans (hc x y i)

/-- One capped host works on every Boolean context. The embedding is
a single relation name and the edge test allows arbitrary image names. -/
theorem capped_name (l : Levels r) (H : BooleanSimpleGraph B V) (hh : Capped l H)
    (hu : ∀ G : BooleanSimpleGraph B V, Capped l G → ∃ f, MapAt ⊤ G H f) :
    CapName l (H.readGraph L) ⊤ ∧
      ∀ c (X : N), CapName l X c → ∃ E, EmbeddingAt L c X (H.readGraph L) E := by
  have hl := ordLabel_inj r.ord
  refine ⟨⟨graph_actual hl H,H,hh,?_⟩,?_⟩
  · intro x y
    rw [BooleanSimpleGraph.readGraph,ground_graphMatrix_read L hl]
  intro c X hX
  obtain ⟨G,hg,_,hr⟩ := hX.normalized
  obtain ⟨m,hm⟩ := hu G hg
  obtain ⟨f,hf⟩ := hm.to_global_named hl
  let E := namedFamilyGraph L f
  have he (p : P) : LocalActualEmbeddingTruth L (condition p) G H E :=
    assignment_to_localActualEmbedding L hl p G H f (hf p)
  refine ⟨E,le_top.trans (family_actual f (fun p => (hf p).1)),?_,?_,?_,?_⟩
  · exact fun x p _ => (condition_le_iff _ _).1 ((he p).total x)
  · intro x z w p hp
    have hy := (condition_le_iff _ _).2 hp
    exact (condition_le_iff _ _).1
      ((le_inf (le_inf le_rfl (hy.trans (inf_le_left.trans inf_le_right)))
        (hy.trans inf_le_right)).trans ((he p).fibre x z w))
  · intro x y hn z w p hp
    have hy := (condition_le_iff _ _).2 hp
    exact (condition_le_iff _ _).1
      ((le_inf (le_inf le_rfl (hy.trans (inf_le_left.trans inf_le_right)))
        (hy.trans inf_le_right)).trans ((he p).injective x y hn z w))
  · intro x y z w
    let d := (c ⊓ assignedPairRead L E x z) ⊓ assignedPairRead L E y w
    have aux : d ⊓ G.bit x y = d ⊓ mem (pair z w) (H.readGraph L) := by
      apply graph_dense_equal
      intro p
      have hd : condition p ⊓ d =
          ((condition p ⊓ assignedPairRead L E x z) ⊓ assignedPairRead L E y w) ⊓ c := by
        unfold d
        ac_rfl
      refine ⟨p,le_rfl,?_⟩
      rw [← inf_assoc _ d (G.bit x y),← inf_assoc _ d (mem (pair z w) (H.readGraph L)),hd,
        inf_right_comm _ c (G.bit x y),inf_right_comm _ c (mem (pair z w) (H.readGraph L))]
      exact congrArg (· ⊓ c) ((he p).signs x y z w)
    rw [hr,← inf_assoc,inf_eq_left.2 (show d ≤ c from inf_le_left.trans inf_le_left)] at aux
    exact aux

#print axioms CapName.normalized
#print axioms capped_name
end MixedBV
end
