import MBV.Number1772
import MBV.Names1772

/-! The two host bounds for actual names over the checked ordinal roster. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

variable {P : Type u} [Preorder P] {ρ t : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage ρ
local notation "L" => (ordLabel (Cardinal.ord ρ))
local notation "N" => Name B

/-- One capped guest defeats all the proposed names on every condition
where the receiving name is a graph. The receivers need no degree bound. -/
def NamedValLower (P : Type u) [Preorder P] (l : Levels ρ) : Prop :=
  ∀ (J : Type u), #J ≤ ρ → ∀ Y : J → Name (PosetRO P),
    ∃ X, CapName l X ⊤ ∧ ∀ j (p : P), GraphAt L (condition p) (Y j) →
      ∀ E, ¬ValEmbeddingAt L (condition p) X (Y j) E

/-- A fixed family of host names on d. Each guest may be given on its own
Boolean context. The index and the embedding are chosen after refinement. -/
def NamedValCover (l : Levels ρ) (J : Type u) (d : B) : Prop :=
  ∃ Y : J → N, (∀ j, CapName l (Y j) d) ∧
    ∀ c (X : N), CapName l X c → ∀ p : P, condition p ≤ d → condition p ≤ c →
      ∃ q ≤ p, ∃ j, ∃ E, ValEmbeddingAt L (condition q) X (Y j) E

def namedValNumber (l : Levels ρ) (d : B) : Cardinal.{u} :=
  sInf {k | ∃ J : Type u, #J = k ∧ NamedValCover l J d}

theorem read_capped {l : Levels ρ} {G : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ)}
    (h : Capped l G) : CapName l (G.readGraph L) ⊤ := by
  refine ⟨graph_actual (ordLabel_inj _) G,G,h,?_⟩
  intro x y
  rw [BooleanSimpleGraph.readGraph,ground_graphMatrix_read L (ordLabel_inj _)]

/-- Normalize once per receiver, on the join of all pieces where it is a
graph. The family passed to the matrix lower bound still has index type J. -/
theorem receiver_matrix (Y : N) :
    ∃ H : BooleanSimpleGraph B V, ∀ d, GraphAt L d Y →
      ∀ x y, d ⊓ H.bit x y = d ⊓ mem (pair (check (L x)) (check (L y))) Y := by
  let A := {d : B // GraphAt L d Y}
  let a := ⨆ d : A, d.val
  have ha : GraphAt L a Y := by
    refine ⟨iSup_le (fun d : A => d.property.dom),?_,?_⟩
    · intro x y
      unfold a
      rw [iSup_inf_eq,iSup_inf_eq]
      exact iSup_congr fun d => d.property.symm x y
    · intro x
      unfold a
      rw [iSup_inf_eq]
      exact bot_unique (iSup_le fun d => (d.property.loopless x).le)
  obtain ⟨H,_,he⟩ := normalizeActualGraph_in_context L Y a ha.dom ha.symm ha.loopless
  refine ⟨H,?_⟩
  intro d hd x y
  have hda : d ≤ a := le_iSup (fun e : A => e.val) ⟨d,hd⟩
  rw [he,← inf_assoc,inf_eq_left.2 hda]

theorem named_val_lower (l : Levels ρ)
    (low : ∀ (J : Type u), #J ≤ ρ → ∀ H : J → BooleanSimpleGraph B V,
      ∃ G, Capped l G ∧ ∀ j (p : P) (f : V → V → B), ¬ValMapAt (condition p) G (H j) f) :
    NamedValLower P l := by
  intro J hj Y
  choose H he using fun j => receiver_matrix (ρ := ρ) (Y j)
  obtain ⟨G,hG,miss⟩ := low J hj H
  refine ⟨G.readGraph L,read_capped hG,?_⟩
  intro j p hY E hE
  have hX (x y : V) : condition p ⊓ G.bit x y =
      condition p ⊓ mem (pair (check (L x)) (check (L y))) (G.readGraph L) := by
    rw [BooleanSimpleGraph.readGraph,ground_graphMatrix_read L (ordLabel_inj _)]
  have hf := ValEmbeddingAt.to_map_on (ordLabel_inj _) hX (he j _ hY) hE
  exact miss j p _ hf

theorem Bank.named_val_upper (hr : ℵ₀ ≤ ρ) (l : Levels ρ) (bank : Bank P ρ t) :
    ∃ J : Type u, #J ≤ t ∧ NamedValCover l J (⊤ : B) := by
  obtain ⟨J,hJ,H,hH,cover⟩ := bank.val_upper hr l
  refine ⟨J,hJ,fun j => (H j).readGraph L,fun j => read_capped (hH j),?_⟩
  intro c X hX p _ hp
  obtain ⟨G,hG,_,he⟩ := hX.normalized
  obtain ⟨q,hq,j,f,hf⟩ := cover G hG p
  refine ⟨q,hq,j,graphMatrix L f,ValMapAt.to_embedding (ordLabel_inj _) ?_ ?_ hf⟩
  · intro x y
    rw [he,← inf_assoc,inf_eq_left.2 ((condition_mono hq).trans hp)]
  · intro x y
    change condition q ⊓ (H j).bit x y = condition q ⊓ mem (pair (check (L x)) (check (L y))) ((H j).readGraph L)
    rw [BooleanSimpleGraph.readGraph,ground_graphMatrix_read L (ordLabel_inj _)]

#print axioms NamedValLower
#print axioms NamedValCover
#print axioms namedValNumber
#print axioms read_capped
#print axioms receiver_matrix
#print axioms named_val_lower
#print axioms Bank.named_val_upper

theorem CapName.restrict {l : Levels ρ} {X : Name (PosetRO P)} {a d : PosetRO P}
    (h : CapName l X a) (hd : d ≤ a) : CapName l X d := by
  obtain ⟨hg,G,hG,he⟩ := h
  refine ⟨⟨hd.trans hg.dom,?_,?_⟩,G,hG,?_⟩
  · intro x y
    simpa only [← inf_assoc,inf_eq_left.2 hd] using congrArg (d ⊓ ·) (hg.symm x y)
  · intro x
    simpa only [← inf_assoc,inf_eq_left.2 hd,inf_bot_eq] using congrArg (d ⊓ ·) (hg.loopless x)
  · intro x y
    simpa only [← inf_assoc,inf_eq_left.2 hd] using congrArg (d ⊓ ·) (he x y)

theorem NamedValCover.restrict {l : Levels ρ} {J : Type u} {a d : PosetRO P}
    (h : NamedValCover l J a) (hd : d ≤ a) : NamedValCover l J d := by
  obtain ⟨Y,hY,cover⟩ := h
  exact ⟨Y,fun j => (hY j).restrict hd,fun c X hX p hp => cover c X hX p (hp.trans hd)⟩

/-- The number of host names on any nonzero Boolean piece, including
a condition and, for nonempty forcing, the entire algebra. -/
theorem named_val_number (hr : ℵ₀ ≤ ρ) (l : Levels ρ) (bank : Bank P ρ (succ ρ))
    (low : ∀ (J : Type u), #J ≤ ρ → ∀ H : J → BooleanSimpleGraph B V,
      ∃ G, Capped l G ∧ ∀ j (p : P) (f : V → V → B), ¬ValMapAt (condition p) G (H j) f)
    (d : B) (hd : d ≠ ⊥) : namedValNumber l d = succ ρ := by
  obtain ⟨J,hJ,hcover⟩ := bank.named_val_upper hr l
  let A := {k | ∃ M : Type u, #M = k ∧ NamedValCover l M d}
  have hit : #J ∈ A := ⟨J,rfl,hcover.restrict le_top⟩
  refine ((csInf_le' hit).trans hJ).antisymm (le_csInf ⟨_,hit⟩ ?_)
  rintro _ ⟨M,rfl,Y,hY,cov⟩
  apply le_of_not_gt
  intro small
  obtain ⟨X,hX,hmiss⟩ := named_val_lower l low M (Order.lt_succ_iff.1 small) Y
  have hp : ∃ p : P, condition p ≤ d := by
    by_contra hn
    exact hd (bot_unique (fun p hp => (hn ⟨p,(condition_le_iff _ _).2 hp⟩).elim))
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq,j,E,hE⟩ := cov ⊤ X hX p hp le_top
  have hq' := (condition_mono hq).trans hp
  exact hmiss j q ((hY j).restrict hq').1 E hE

#check named_val_lower
#check Bank.named_val_upper
#check named_val_number
#print axioms CapName.restrict
#print axioms NamedValCover.restrict
#print axioms named_val_number
end MixedBV
end
