import CountPred
import IU311LiteralOrdinary

namespace InvariantsUniversality.CountArity.Dock.Bind
open Set Function IU311OrdinalReadout IU311Omit IU311BooleanCells IU311ActualSupport
open IU311OrdinaryWhole IU311UnaryBlocks IU311LiteralOrdinary
open scoped Classical
noncomputable section

theorem reverseOrder (s t : Hat) :
    t.val ⊆ s.val ↔ ∀ p ∈ Ranked.shape s t, true ∈ p → false ∈ p := by
  constructor
  · rintro h _ ⟨d,sub,rfl⟩ a
    refine mem_sInter.mpr fun p hp => ?_
    have ha := mem_sInter.mp a p hp
    rcases sub hp with rfl|rfl|⟨z,rfl⟩
    · contradiction
    · trivial
    · exact h ha
  · intro h z hz
    have a : Ranked.col s t z ∈ Ranked.shape s t :=
      ⟨{Ranked.col s t z},singleton_subset_iff.mpr (Or.inr (Or.inr ⟨z,rfl⟩)),sInter_singleton _⟩
    exact h _ a hz

theorem shapePair {s t u v : Hat} (d : s ≠ t) (e : u ≠ v)
    (eq : Ranked.shape s t = Ranked.shape u v) :
    shape (duo s t d) = shape (duo u v e) := by
  have l : s.val ⊆ t.val ↔ u.val ⊆ v.val := by
    rw [orderFromShape,orderFromShape,eq]
  have r : t.val ⊆ s.val ↔ v.val ⊆ u.val := by
    rw [reverseOrder,reverseOrder,eq]
  exact Subset.antisymm (shapeSub d e l.mpr r.mpr) (shapeSub e d l.mp r.mp)

def observation (h : X → Hat) (g : Names → Row) (mg : Measurable g)
    (hg : ∀ b, allRows (g b) = h (x b)) : ListObservation 1 where
  value t := h (t 0)
  lift q := g (total (q 0))
  borel := by
    rw [sameOption]
    exact mg.comp (total_meas.comp (measurable_pi_apply 0))
  computes := by
    intro q t a
    exact congrArg Subtype.val ((hg _).trans (congrArg h (total_value (a 0))))

variable {J : Type}

theorem core (a : J → X → Hat) (O : J → ListObservation 1)
    (hv : ∀ j t, (O j).value t = a j (t 0)) (e : Hat ↪ X) :
    Core (m := fun _ : J => 1) O e = Join.supp (fun j => a j ∘ e) := by
  funext w
  ext r
  constructor
  · intro hr j s h
    rw [← unary_tupleUnion (n := 1) rfl s]
    apply hr j
    rw [out,hv]
    exact h
  · intro hr j t h
    rw [out,hv] at h
    exact mem_iUnion.mpr ⟨0,hr j (t 0) h⟩

theorem locality (a : J → Hat → Hat)
    (laws : ∀ j, UnaryLaw (fun s => (a j s).val) (Join.supp a)) : Join.Locality a := by
  have piece (j : J) (s : Hat) (w : Cantor) (hw : w ∈ (a j s).val) :
      ∃ F : Finset Cantor, (F : Set Cantor) = Join.supp a w ∧ (F : Set Cantor) ⊆ s.val := by
    rw [(laws j).pieces s] at hw
    obtain ⟨F,hF⟩ := mem_iUnion.mp hw
    obtain ⟨sub,b⟩ := mem_iUnion.mp hF
    exact ⟨F,b.2,sub⟩
  refine ⟨?_,?_,?_⟩
  · intro j s w hw
    obtain ⟨F,e,_⟩ := piece j s w hw
    rw [← e]
    exact F.finite_toSet
  · intro j s t w eq hw
    obtain ⟨F,e,sub⟩ := piece j s w hw
    have st : (F : Set Cantor) ⊆ t.val :=
      fun z hz => (eq z (e ▸ hz)).mp (sub hz)
    rw [(laws j).pieces t]
    exact mem_iUnion.mpr ⟨F,mem_iUnion.mpr ⟨st,⟨s,hw⟩,e⟩⟩
  · intro j nonflat F hf
    have vary : ∃ s t, (a j s).val ≠ (a j t).val := by
      by_contra! h
      exact nonflat (fun s t => Subtype.ext (h s t))
    apply ((laws j).every_infinite vary hf.toFinset).mono
    rintro w ⟨hit,eq⟩
    exact ⟨eq.symm.trans hf.coe_toFinset,hit⟩

theorem mixed : Ranked.Mixed := by
  intro J K _ _ h p lifts meas
  choose g mg hg using lifts
  let O (j : J) := observation (h j) (g j) (mg j) (hg j)
  obtain ⟨e,M,r⟩ := printed_3_1_1_ZFC (fun _ : K => 2) (fun _ => Bool)
    (fun k => query (p k)) (fun k => query_read _ (meas k)) (fun _ : J => 1) O
  obtain ⟨L,mL,eq⟩ := r.borel
  rw [sameOption] at mL
  refine ⟨e,L,mL,eq,locality _ ?_,?_⟩
  · intro j
    rw [← core h O (fun _ _ => rfl) e]
    exact r.unary (Sum.inl j) rfl
  · intro k s t u v d f a
    exact r.ordinals k (duo s t d) (duo u v f) (shapePair d f a)

end
end InvariantsUniversality.CountArity.Dock.Bind
