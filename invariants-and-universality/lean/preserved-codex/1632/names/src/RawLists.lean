import RawReflection

/-! Feed a raw name for a list into the frozen list assertions.
The joins for possible embedding graphs run over all well-founded names. -/
noncomputable section
namespace IU1632.Raw
open EastonBV EastonBV.Name FirstOrder FirstOrder.Language Cardinal
universe u
variable {B K τ J : Type u} [CompleteBooleanAlgebra B] {L : Language.{u,u}} {p : B}
  {κ : Cardinal.{u}}

/-- A list is one raw graph on the checked indices, each entry itself
a raw structure name. -/
def listValue (L : Language.{u,u}) (κ : Cardinal.{u}) (τ : Type u) (s : Name B) : B :=
  reads τ s ⊓ ⨅ t : τ, hostValue L κ (read s t)

def entry (L : Language.{u,u}) (s : Name B) (t : τ) := decode L (read s t)

def rawCovers (L : Language.{u,u}) (p : B) (τ : Type u) (s : Name B)
    (N : J → Type u) [∀ j, L.Structure (N j)] : Prop :=
  (∀ (M : Type u) [L.Structure M],
    p ≤ ⨆ t : τ, ⨆ E : Name B, (entry L s t).embedding M E →
    ∃ j, Nonempty (M ↪[L] N j)) ∧
  (∀ (M : Type u) [L.Structure M],
    p ≤ ⨆ t : τ, ⨆ E : Name B, (entry L s t).elementary M E →
    ∃ j, Nonempty (M ↪ₑ[L] N j))

variable {s : Name B}

private theorem passCover [Nonempty K] (T : ∀ t : τ, Attachment (entry L s t) p K)
    {N : J → Type u} [∀ j, L.Structure (N j)]
    (h : Covers (fun t => (T t).presentation) N) : rawCovers L p τ s N := by
  constructor
  · intro M m hm
    apply h.1 M
    refine (inf_eq_left.mpr hm).symm.le.trans ?_
    simp only [inf_iSup_eq]
    refine iSup_mono fun t => iSup_le fun E => ?_
    obtain ⟨e,_,he⟩ := (T t).liftEmbedding inf_le_left M E inf_le_right
    exact le_iSup_of_le e he
  · intro M m hm
    apply h.2 M
    refine (inf_eq_left.mpr hm).symm.le.trans ?_
    simp only [inf_iSup_eq]
    refine iSup_mono fun t => iSup_le fun E => ?_
    obtain ⟨e,_,he⟩ := (T t).liftElementary inf_le_left M E inf_le_right
    exact le_iSup_of_le e he

/-- One family of raw enumerations, independent of the ground guest. -/
theorem lists (hκ : ℵ₀ ≤ κ) (hp : ⊥ < p) (hs : p ≤ listValue L κ τ s)
    (F : Family κ.ord.ToType p) :
    ∃ (J : Type u) (N : J → Type u) (_ : ∀ j, L.Structure (N j)),
      #J ≤ κ * #τ ∧ (∀ j, Nonempty (N j) ∧ #(N j) ≤ κ) ∧
      rawCovers L p τ s N ∧
      ∃ D : ∀ t : τ, Roster (entry L s t).A p κ.ord.ToType,
       ∀ (t : τ) (q : B), ⊥ < q → q ≤ p →
        ∃ (j : J) (g : Index B κ.ord.ToType → N j),
          Preserves (entry L s t) q (N j) (D t).realize g := by
  have hinf : Infinite κ.ord.ToType := infinite_iff.mpr (hκ.trans_eq (mk_ord_toType κ).symm)
  let T (t : τ) : Attachment (entry L s t) p κ.ord.ToType :=
    Classical.choice (attach hp ((hs.trans inf_le_right).trans (iInf_le _ t)))
  obtain ⟨J,N,sN,hJ,hn,hd,hc⟩ := listReflection (fun t => (T t).presentation)
    hp (fun t => (T t).small) F
  rw [mk_ord_toType] at hJ
  refine ⟨J,N,sN,hJ,fun j => ⟨(hn j).1, (hn j).2.trans_eq (mk_ord_toType κ)⟩,
    passCover T hc, fun t => (T t).D, ?_⟩
  intro t q hq hqp
  obtain ⟨j,g,hg⟩ := hd t q hq hqp
  exact ⟨j,g,(T t).preserves hqp g hg⟩

/-- A complete theory keeps the original list index type. -/
theorem completeLists (hκ : ℵ₀ ≤ κ) (hp : ⊥ < p) (hs : p ≤ listValue L κ τ s)
    (F : Family κ.ord.ToType p) (hL : L.card ≤ κ) {U : L.Theory} (hU : U.IsComplete)
    (ht : ∀ t : τ, ∀ φ ∈ U, p ≤ (entry L s t).sentence φ) :
    ∃ (N : τ → Type u) (_ : ∀ t, L.Structure (N t)),
      (∀ t, Nonempty (N t) ∧ (N t ⊨ U) ∧ #(N t) ≤ κ) ∧ rawCovers L p τ s N ∧
      ∃ D : ∀ t : τ, Roster (entry L s t).A p κ.ord.ToType,
       ∀ (t : τ) (q : B), ⊥ < q → q ≤ p →
        ∃ g : Index B κ.ord.ToType → N t, Preserves (entry L s t) q (N t) (D t).realize g := by
  have hinf : Infinite κ.ord.ToType := infinite_iff.mpr (hκ.trans_eq (mk_ord_toType κ).symm)
  let T (t : τ) : Attachment (entry L s t) p κ.ord.ToType :=
    Classical.choice (attach hp ((hs.trans inf_le_right).trans (iInf_le _ t)))
  obtain ⟨N,sN,hn,hd,hc⟩ := completeReflection (fun t => (T t).presentation)
    hp (fun t => (T t).small) F (hL.trans_eq (mk_ord_toType κ).symm) hU
    (fun t φ hφ => (cuts ((T t).sentence_match φ) le_rfl).mp (ht t φ hφ))
  refine ⟨N,sN,fun t => ⟨(hn t).1, (hn t).2.1, (hn t).2.2.trans_eq (mk_ord_toType κ)⟩,
    passCover T hc, fun t => (T t).D, ?_⟩
  intro t q hq hqp
  obtain ⟨g,hg⟩ := hd t q hq hqp
  exact ⟨g,(T t).preserves hqp g hg⟩

end IU1632.Raw

#print axioms IU1632.Raw.lists
#print axioms IU1632.Raw.completeLists
