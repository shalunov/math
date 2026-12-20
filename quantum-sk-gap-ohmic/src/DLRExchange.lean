module
public import DLRConsequences


/-! Generate -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset

abbrev TwinsP := PathP × PathP
def sampledP {n : ℕ} (x : SiteX n → ℝ) (p : TwinsP) :=
  (sampleP x p.1,sampleP x p.2)
theorem sampledMeasP {n : ℕ} (x : SiteX n → ℝ) : Measurable (sampledP x) :=
  ((sampleMeas x).comp measurable_fst).prodMk ((sampleMeas x).comp measurable_snd)

def shortP : Set (Set TwinsP) := {E | MeasurableSet E ∧ ∃ s : Finset ℝ,
  ∀ p q : TwinsP, (∀ t ∈ s, bitP p.1 t = bitP q.1 t ∧ bitP p.2 t = bitP q.2 t) →
    (p ∈ E ↔ q ∈ E)}

theorem shortPiP : IsPiSystem shortP := by
  rintro E ⟨e,s,u⟩ F ⟨f,t,v⟩ _
  exact ⟨e.inter f,s ∪ t,fun p q k =>
    and_congr (u p q (fun a h => k a (mem_union_left _ h)))
      (v p q (fun a h => k a (mem_union_right _ h)))⟩

theorem shortGenP : (inferInstance : MeasurableSpace TwinsP) =
    MeasurableSpace.generateFrom shortP := by
  apply le_antisymm _ (MeasurableSpace.generateFrom_le fun _ e => e.1)
  suffices v : @Measurable TwinsP TwinsP (MeasurableSpace.generateFrom shortP) inferInstance id by
    simpa only [MeasurableSpace.comap_id] using measurable_iff_comap_le.mp v
  let _ : MeasurableSpace TwinsP := MeasurableSpace.generateFrom shortP
  have l : Measurable (fun p : TwinsP => bitP p.1) := by
    apply measurable_pi_lambda
    intro t E h
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨(bitMeas t).comp measurable_fst h,{t},fun p q w =>
      iff_of_eq (congrArg (· ∈ E) (w t (mem_singleton_self _)).1)⟩
  have r : Measurable (fun p : TwinsP => bitP p.2) := by
    apply measurable_pi_lambda
    intro t E h
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨(bitMeas t).comp measurable_snd h,{t},fun p q w =>
      iff_of_eq (congrArg (· ∈ E) (w t (mem_singleton_self _)).2)⟩
  have a : Measurable (fun p : TwinsP => p.1) := l.subtype_mk
  have b : Measurable (fun p : TwinsP => p.2) := r.subtype_mk
  exact a.prodMk b

theorem extendTimesP (s : Finset ℝ) (T : ℝ) :
    ∃ n : ℕ, ∃ x : SiteX n → ℝ, StrictMono x ∧ -T ∈ Set.range x ∧ T ∈ Set.range x ∧
      ∀ t ∈ s, t ∈ Set.range x := by
  let A := insert (-T) (insert T s)
  have e : A.Nonempty := ⟨-T,mem_insert_self _ _⟩
  have v := card_pos.mpr e
  let n := A.card-1
  have k : A.card = n+1 := by unfold n;omega
  refine ⟨n,_,(A.orderEmbOfFin k).strictMono,?_⟩
  rw [range_orderEmbOfFin]
  simp [A]
  aesop

end Marked
end
end

/-! Cylinder -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset

theorem shortExtP {μ ν : Measure TwinsP} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (T : ℝ) (total : μ Set.univ = ν Set.univ)
    (h : ∀ {n} (x : SiteX n → ℝ), StrictMono x → -T ∈ Set.range x → T ∈ Set.range x →
      ∀ a b, μ (sampledP x ⁻¹' {(a,b)}) = ν (sampledP x ⁻¹' {(a,b)})) : μ = ν := by
  refine MeasureTheory.ext_of_generate_finite shortP shortGenP shortPiP ?_ total
  rintro E ⟨_,s,k⟩
  obtain ⟨n,x,o,l,r,w⟩ := extendTimesP s T
  have q : μ.map (sampledP x) = ν.map (sampledP x) := by
    apply Measure.ext_of_singleton
    rintro ⟨a,b⟩
    rw [Measure.map_apply (sampledMeasP x) (measurableSet_singleton _),
      Measure.map_apply (sampledMeasP x) (measurableSet_singleton _),h x o l r]
  have u : sampledP x ⁻¹' (sampledP x '' E) = E := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro p ⟨z,e,f⟩
    apply (k z p ?_).mp e
    intro t d
    obtain ⟨i,rfl⟩ := w t d
    exact ⟨congrFun (congrArg Prod.fst f) i,congrFun (congrArg Prod.snd f) i⟩
  have m : MeasurableSet (sampledP x '' E) := (Set.to_countable _).measurableSet
  have j := congrArg (fun z : Measure _ => z (sampledP x '' E)) q
  simpa only [Measure.map_apply (sampledMeasP x) m,u] using j

def switchP (T : ℝ) (p : TwinsP) := (glueP T p.1 p.2,glueP T p.2 p.1)
def agreeP (T : ℝ) := {p : TwinsP | bitP p.1 (-T) = bitP p.2 (-T) ∧ bitP p.1 T = bitP p.2 T}
theorem switchMeasP (T : ℝ) : Measurable (switchP T) :=
  (glueMeas T).prodMk ((glueMeas T).comp measurable_swap)
theorem agreeMeasP (T : ℝ) : MeasurableSet (agreeP T) :=
  (measurableSet_eq_fun ((bitMeas (-T)).comp measurable_fst)
    ((bitMeas (-T)).comp measurable_snd)).inter
      (measurableSet_eq_fun ((bitMeas T).comp measurable_fst)
        ((bitMeas T).comp measurable_snd))

theorem switchTwiceP (T : ℝ) (p : TwinsP) : switchP T (switchP T p) = p := by
  apply Prod.ext <;> apply Subtype.ext <;> funext t <;>
    simp only [switchP,glueP,stitchP,bitP] <;> split <;> rfl
theorem switchAgreeP (T : ℝ) (p : TwinsP) : switchP T p ∈ agreeP T ↔ p ∈ agreeP T := by
  simp only [switchP,agreeP,Set.mem_ofPred_eq,glueP,stitchP,bitP]
  split_ifs <;> simp [eq_comm]

end Marked
end
end

/-! Trade -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ} {T : ℝ} {x : SiteX n → ℝ} {a b : Spins n}

def matchP (T : ℝ) (x : SiteX n → ℝ) (a b : Spins n) :=
  ∀ i, x i = -T ∨ x i = T → a i = b i

def exchangeP (T : ℝ) (x : SiteX n → ℝ) (a b : Spins n) : Spins n :=
  fun i => if x i ∈ Set.Ico (-T) T then b i else a i

theorem matchSampleP (l : -T ∈ Set.range x) (r : T ∈ Set.range x) (p : TwinsP) :
    p ∈ agreeP T ↔ matchP T x (sampleP x p.1) (sampleP x p.2) := by
  constructor
  · intro e i h
    unfold sampleP
    rcases h with k|k
    · rw [k];exact e.1
    · rw [k];exact e.2
  · obtain ⟨i,v⟩ := l
    obtain ⟨j,w⟩ := r
    intro h
    exact ⟨v ▸ (show bitP p.1 (x i) = bitP p.2 (x i) from h i (.inl v)),
      w ▸ (show bitP p.1 (x j) = bitP p.2 (x j) from h j (.inr w))⟩

theorem traceExchangeP (T : ℝ) (x : SiteX n → ℝ) (p : TwinsP) :
    sampledP x (switchP T p) =
      (exchangeP T x (sampledP x p).1 (sampledP x p).2,
       exchangeP T x (sampledP x p).2 (sampledP x p).1) := rfl

theorem matchExchangeP (e : matchP T x a b) :
    matchP T x (exchangeP T x a b) (exchangeP T x b a) := by
  intro i h; simp only [exchangeP,e i h]

theorem switchPreP (T : ℝ) (x : SiteX n → ℝ) (a b : Spins n) :
    (sampledP x ∘ switchP T) ⁻¹' {(a,b)} =
    sampledP x ⁻¹' {(exchangeP T x a b,exchangeP T x b a)} := by
  ext p
  change sampledP x (switchP T p) = _ ↔ sampledP x p = _
  constructor
  · intro h
    simpa only [switchTwiceP,h] using traceExchangeP T x (switchP T p)
  · intro h
    rw [traceExchangeP,h]
    apply Prod.ext <;> funext i <;> simp only [exchangeP] <;> split <;> rfl

theorem noSplitP (e : StrictMono x) {u : ℝ} (w : u ∈ Set.range x) (i : Fin n)
    (k : x i.castSucc < u) (v : u ≤ x i.succ) : x i.succ = u := by
  obtain ⟨j,rfl⟩ := w
  have h := e.lt_iff_lt.mp k
  have l := e.le_iff_le.mp v
  apply congrArg x
  exact le_antisymm (show i.succ.val ≤ j.val from h) l

theorem tradeEdgeP (e : StrictMono x) (l : -T ∈ Set.range x) (r : T ∈ Set.range x)
    (w : matchP T x a b) (i : Fin n) (f : Bool → Bool → ℝ) :
    f (exchangeP T x a b i.castSucc) (exchangeP T x a b i.succ) *
      f (exchangeP T x b a i.castSucc) (exchangeP T x b a i.succ) =
    f (a i.castSucc) (a i.succ) * f (b i.castSucc) (b i.succ) := by
  have o : x i.castSucc < x i.succ := e Fin.castSucc_lt_succ
  unfold exchangeP
  split_ifs with u v v
  · exact mul_comm _ _
  · have j := w i.succ (.inr (noSplitP e r i u.2
      (le_of_not_gt fun h => v ⟨u.1.trans o.le,h⟩)))
    rw [j,mul_comm]
  · have j := w i.succ (.inl (noSplitP e l i
      (lt_of_not_ge fun h => u ⟨h,o.trans v.2⟩) v.1))
    rw [j]
  · rfl

theorem tradePiecesP (Γ : ℝ) (e : StrictMono x) (l : -T ∈ Set.range x) (r : T ∈ Set.range x)
    (w : matchP T x a b) :
    piecesP Γ x (exchangeP T x a b)*piecesP Γ x (exchangeP T x b a) =
      piecesP Γ x a * piecesP Γ x b := by
  unfold piecesP
  rw [← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => tradeEdgeP e l r w i _

end Marked
end
end

/-! Invariant -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ} {T : ℝ} {x : SiteX n → ℝ} {a b : Spins n}

variable {Γ : ℝ} {μ : Measure PathP} [IsProbabilityMeasure μ]
def equalLawP (μ : Measure PathP) (T : ℝ) := (μ.prod μ).restrict (agreeP T)

instance equalFiniteP (μ : Measure PathP) [IsProbabilityMeasure μ] (T : ℝ) :
    IsFiniteMeasure (equalLawP μ T) := by unfold equalLawP;infer_instance

theorem atomTwinsP (p : RateP Γ μ) (e : StrictMono x)
    (l : -T ∈ Set.range x) (r : T ∈ Set.range x) (a b : Spins n) [Decidable (matchP T x a b)] :
    (equalLawP μ T).real (sampledP x ⁻¹' {(a,b)}) =
      if matchP T x a b then ((1/2)*piecesP Γ x a)*((1/2)*piecesP Γ x b) else 0 := by
  rw [equalLawP,measureReal_restrict_apply ((sampledMeasP x) (measurableSet_singleton _))]
  have v (q) (h : q ∈ sampledP x ⁻¹' {(a,b)}) : q ∈ agreeP T ↔ matchP T x a b := by
    rw [matchSampleP l r]
    change matchP T x (sampledP x q).1 (sampledP x q).2 ↔ _
    rw [show sampledP x q = (a,b) from h]
  split
  · next h =>
    rw [Set.inter_eq_self_of_subset_left (show sampledP x ⁻¹' {(a,b)} ⊆ agreeP T from
      fun q y => (v q y).mpr h)]
    have w : sampledP x ⁻¹' {(a,b)} = cylP x a ×ˢ cylP x b := by
      ext q;exact Prod.mk.injEq _ _ _ _ |>.to_iff
    rw [w,measureReal_prod_prod,priorRestriction p x e,priorRestriction p x e]
  · next h =>
    have w : sampledP x ⁻¹' {(a,b)} ∩ agreeP T = ∅ :=
      Set.eq_empty_of_forall_notMem (fun q u => h ((v q u.1).mp u.2))
    rw [w,measureReal_empty]

theorem freeExchangeP (p : RateP Γ μ) (T : ℝ) :
    (equalLawP μ T).map (switchP T) = equalLawP μ T := by
  classical
  refine shortExtP T (by rw [Measure.map_apply (switchMeasP T) MeasurableSet.univ,
    Set.preimage_univ]) ?_
  intro n x o l r a b
  rw [Measure.map_apply (switchMeasP T) ((sampledMeasP x) (measurableSet_singleton _)),
    ← Set.preimage_comp,switchPreP]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← measureReal_def,← measureReal_def,atomTwinsP p o l r,atomTwinsP p o l r]
  by_cases k : matchP T x a b
  · rw [if_pos k,if_pos (matchExchangeP k)]
    linarith only [tradePiecesP Γ o l r k]
  · have y : ¬matchP T x (exchangeP T x a b) (exchangeP T x b a) := by
      intro w
      apply k
      intro i q
      have z := w i q
      unfold exchangeP at z
      split at z
      · exact z.symm
      · exact z
    rw [if_neg k,if_neg y]

end Marked
end
end


#check Marked.sampledMeasP
#print axioms Marked.sampledMeasP
#check Marked.shortPiP
#print axioms Marked.shortPiP
#check Marked.shortGenP
#print axioms Marked.shortGenP
#check Marked.extendTimesP
#print axioms Marked.extendTimesP
#check Marked.shortExtP
#print axioms Marked.shortExtP
#check Marked.switchMeasP
#print axioms Marked.switchMeasP
#check Marked.agreeMeasP
#print axioms Marked.agreeMeasP
#check Marked.switchTwiceP
#print axioms Marked.switchTwiceP
#check Marked.switchAgreeP
#print axioms Marked.switchAgreeP
#check Marked.matchSampleP
#print axioms Marked.matchSampleP
#check Marked.traceExchangeP
#print axioms Marked.traceExchangeP
#check Marked.matchExchangeP
#print axioms Marked.matchExchangeP
#check Marked.switchPreP
#print axioms Marked.switchPreP
#check Marked.noSplitP
#print axioms Marked.noSplitP
#check Marked.tradeEdgeP
#print axioms Marked.tradeEdgeP
#check Marked.tradePiecesP
#print axioms Marked.tradePiecesP
#check Marked.atomTwinsP
#print axioms Marked.atomTwinsP
#check Marked.freeExchangeP
#print axioms Marked.freeExchangeP
