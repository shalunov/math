import MBV.Tuple1772
import MBV.Named1772

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2200000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P I J : Type u} [Preorder P] {ρ : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage ρ
local notation "N" => Name B
local notation "L" => ordLabel ρ.ord

/-- The receiving names are arbitrary. The decoded names are already fixed
when the small graph names are presented. Only one root image and one
condition are used across all coordinates of the resulting tuple. -/
theorem named_root_image_decoder (hr : ρ.IsSingular) (l : Levels ρ)
    (b : I → Cardinal.{u}) (small : #I < ρ) (hi : ∀ i, ℵ₀ ≤ b i)
    (lt : ∀ i, b i < ρ) (hw : ∀ i, #I ≤ b i) (Y : J → N) :
    ∃ D : J × V → I → N,
      (∀ jv i, GraphAt (ordLabel (b i).ord) ⊤ (D jv i)) ∧
      ∀ (c : B) (U : I → N), (∀ i, GraphAt (ordLabel (b i).ord) c (U i)) →
      ∃ X : N, CapName l X ⊤ ∧ ∃ root : V,
        ∀ j (p : P), condition p ≤ c → GraphAt L (condition p) (Y j) →
        ∀ E, ValEmbeddingAt L (condition p) X (Y j) E →
        ∃ q ≤ p, ∃ v : V, condition q ≤ assignedPairRead L E root (check (L v)) ∧
          ∃ g : I → N,
          ∀ i, EmbeddingAt (ordLabel (b i).ord) (condition q) (U i) (D (j,v) i) (g i) := by
  choose H hH using fun j => receiver_matrix (ρ := ρ) (Y j)
  obtain ⟨D,read⟩ := root_image_decoder hr l b small hi lt hw H
  refine ⟨fun jv i => (D jv i).readGraph (ordLabel (b i).ord),
    fun jv i => graph_actual (ordLabel_inj _) _,?_⟩
  intro c U hU
  choose G hG using fun i => receiver_matrix (ρ := b i) (U i)
  obtain ⟨X,hX,root,force⟩ := read G
  refine ⟨X.readGraph L,read_capped hX,root,?_⟩
  intro j p hp hY E hE
  have eq (x y : V) : condition p ⊓ X.bit x y =
      condition p ⊓ mem (pair (check (L x)) (check (L y))) (X.readGraph L) := by
    rw [BooleanSimpleGraph.readGraph,ground_graphMatrix_read L (ordLabel_inj _)]
  have hf := ValEmbeddingAt.to_map_on (ordLabel_inj _) eq (hH j _ hY) hE
  obtain ⟨q,hq,v,hv,g,hg⟩ := force j p _ hf
  refine ⟨q,hq,v,hv,fun i => graphMatrix (ordLabel (b i).ord) (g i),?_⟩
  intro i
  apply (hg i).to_embedding (ordLabel_inj _)
  · intro x y
    have hc := (condition_mono hq).trans hp
    simpa only [← inf_assoc,inf_eq_left.mpr hc] using
      congrArg (condition q ⊓ ·) (hG i c (hU i) x y)
  · intro x y
    let lab := ordLabel (b i).ord
    change condition q ⊓ (D (j,v) i).bit x y = condition q ⊓
      mem (pair (check (lab x)) (check (lab y))) ((D (j,v) i).readGraph lab)
    rw [BooleanSimpleGraph.readGraph,ground_graphMatrix_read lab (ordLabel_inj _)]

/-- In particular, a covering family gives a cofinal family in the
coordinate product indexed only by the original index and a root image. -/
theorem NamedValCover.cofinal_tuple (hr : ρ.IsSingular) {l : Levels ρ}
    (b : I → Cardinal.{u}) (small : #I < ρ) (hi : ∀ i, ℵ₀ ≤ b i)
    (lt : ∀ i, b i < ρ) (hw : ∀ i, #I ≤ b i)
    {d : B} (h : NamedValCover l J d) :
    ∃ D : J × V → I → N,
      (∀ jv i, GraphAt (ordLabel (b i).ord) ⊤ (D jv i)) ∧
      ∀ (c : B) (U : I → N), (∀ i, GraphAt (ordLabel (b i).ord) c (U i)) →
      ∀ p : P, condition p ≤ d → condition p ≤ c →
        ∃ q ≤ p, ∃ jv, ∃ g : I → N,
          ∀ i, EmbeddingAt (ordLabel (b i).ord) (condition q) (U i) (D jv i) (g i) := by
  obtain ⟨Y,hY,cov⟩ := h
  obtain ⟨D,hD,read⟩ := named_root_image_decoder hr l b small hi lt hw Y
  refine ⟨D,hD,?_⟩
  intro c U hU p hd hc
  obtain ⟨X,hX,_,force⟩ := read c U hU
  obtain ⟨s,hs,j,E,hE⟩ := cov ⊤ X hX p hd le_top
  obtain ⟨q,hq,v,_,g,hg⟩ := force j s ((condition_mono hs).trans hc)
    ((hY j).restrict ((condition_mono hs).trans hd)).1 E hE
  exact ⟨q,hq.trans hs,(j,v),g,hg⟩

#print axioms named_root_image_decoder
#print axioms NamedValCover.cofinal_tuple
end MixedBV
end
