import MarkerClosure
import Mathlib.Topology.Perfect
import TauKU
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Maps.Proper.Basic

/-! The independent Cantor family for Marker, Lemma 2.7. A generic
sequence of finite Boolean tables defines a continuous map. For each
tuple of disjoint input cylinders its output meets every specified
dense open requirement, simultaneously over the entire tuple of cylinders.
We apply this to complements of graphs and to all repetition patterns. -/

open Set Filter Topology PiNat Function

namespace IU.Ch5.Marker

abbrev C := ℕ → Bool

private abbrev Table := Σ m : ℕ, (Fin m → Bool) → Bool
private abbrev Space := ℕ → Table

private def bits (m : ℕ) (x : C) : Fin m → Bool := fun i => x i.val

private theorem cont_bits (m : ℕ) : Continuous (bits m) :=
  continuous_pi fun i => continuous_apply i.val

private def readBit (f : Table) (x : C) : Bool := f.2 (bits f.1 x)

private def code (a : Space) (x : C) : C := fun n => readBit (a n) x

private theorem cont_code : Continuous (fun w : Space × C => code w.1 w.2) := by
  refine continuous_pi fun n => continuous_iff_continuousAt.mpr fun p => ?_
  have fixed : Continuous (fun w : Space × C => readBit (p.1 n) w.2) :=
    (continuous_of_discreteTopology (f := (p.1 n).2)).comp ((cont_bits _).comp continuous_snd)
  apply fixed.continuousAt.congr
  have near : ∀ᶠ w : Space × C in 𝓝 p, w.1 n = p.1 n := by
    have he : Continuous (fun w : Space × C => w.1 n) :=
      (continuous_apply n).comp continuous_fst
    exact ((isOpen_discrete ({p.1 n} : Set Table)).preimage he).mem_nhds
      (show p ∈ (fun w : Space × C => w.1 n) ⁻¹' {p.1 n} from rfl)
  exact near.mono fun w hw => by simp only [code,hw]

variable {ι : Type} [Finite ι]

/-- Replace a finite prefix in each of finitely many streams. -/
private def overwrite {k : ℕ} (p : ι → Fin k → Bool) (z : ι → C) (i : ι) : C :=
  fun n => if h : n < k then p i ⟨n,h⟩ else z i n

omit [Finite ι] in
private theorem cont_overwrite {k : ℕ} (p : ι → Fin k → Bool) :
    Continuous (overwrite p) := by
  refine continuous_pi fun i => continuous_pi fun n => ?_
  by_cases h : n < k
  · simp only [overwrite,dite_eq_left h]
    exact continuous_const
  · simp only [overwrite,dite_eq_right h]
    exact (continuous_apply n).comp (continuous_apply i)

private theorem open_overwrite {k : ℕ} (p : ι → Fin k → Bool) :
    IsOpenMap (overwrite p) := by
  intro U hU
  have eq : overwrite p '' U =
      {w | (fun i => bits k (w i)) = p} ∩
      ⋃ q : ι → Fin k → Bool, overwrite q ⁻¹' U := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨?_,mem_iUnion.mpr ⟨fun i => bits k (z i),?_⟩⟩
      · change (fun i => bits k (overwrite p z i)) = p
        funext i j
        simp [bits,overwrite]
      · rw [mem_preimage]
        convert hz using 1
        funext i j
        by_cases h : j < k <;> simp [overwrite,bits,h]
    · rintro ⟨hw,hw'⟩
      obtain ⟨q,hq⟩ := mem_iUnion.mp hw'
      refine ⟨overwrite q w,hq,?_⟩
      change (fun i => bits k (w i)) = p at hw
      subst p
      funext i j
      by_cases h : j < k <;> simp [overwrite,bits,h]
  rw [eq]
  have h : Continuous (fun w : ι → C => fun i => bits k (w i)) :=
    continuous_pi fun i => (cont_bits k).comp (continuous_apply i)
  exact ((isOpen_discrete {p}).preimage h).inter
    (isOpen_iUnion fun q => hU.preimage (cont_overwrite q))

/-- A fixed tuple of disjoint cylinders must be carried into D. -/
private def covers {m : ℕ} (s : ι → Fin m → Bool) (D : Set (ι → C)) : Set Space :=
  {a | ∀ x : ι → C, (∀ i, bits m (x i) = s i) → code a ∘ x ∈ D}

omit [Finite ι] in
private theorem open_covers {m : ℕ} (s : ι → Fin m → Bool) {D : Set (ι → C)}
    (ho : IsOpen D) : IsOpen (covers s D) := by
  let bad := {w : Space × (ι → C) | (∀ i, bits m (w.2 i) = s i) ∧ code w.1 ∘ w.2 ∉ D}
  have badClosed : IsClosed bad := by
    have a : IsClosed {w : Space × (ι → C) | ∀ i, bits m (w.2 i) = s i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_eq
        ((cont_bits m).comp ((continuous_apply i).comp continuous_snd)) continuous_const
    have b : Continuous (fun w : Space × (ι → C) => code w.1 ∘ w.2) :=
      continuous_pi fun i => cont_code.comp
        (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
    exact a.inter (ho.isClosed_compl.preimage b)
  have eq : covers s D = (Prod.fst '' bad)ᶜ := by
    ext a
    constructor
    · rintro ha ⟨⟨b,x⟩,⟨hx,hb⟩,rfl⟩
      exact hb (ha x hx)
    · intro ha x hx
      by_contra h
      exact ha ⟨(a,x),⟨hx,h⟩,rfl⟩
  rw [eq]
  exact (isClosedMap_fst_of_compactSpace _ badClosed).isOpen_compl

private theorem dense_covers {m : ℕ} (s : ι → Fin m → Bool) (hs : Injective s)
    {D : Set (ι → C)} (ho : IsOpen D) (hd : Dense D) : Dense (covers s D) := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨a,ha⟩
  obtain ⟨_,⟨b,k,rfl⟩,_,sub⟩ :=
    (isTopologicalBasis_cylinders (fun _ => Table)).exists_subset_of_mem_open ha hU
  have tails : ∀ᶠ z in residual (ι → C), ∀ p : ι → Fin k → Bool, overwrite p z ∈ D :=
    eventually_all.mpr fun p => residual_of_dense_open (ho.preimage (cont_overwrite p))
      (hd.preimage (open_overwrite p))
  obtain ⟨z,hz⟩ := (dense_of_mem_residual tails).nonempty
  let c (n : ℕ) : Table := if n < k then b n else
    ⟨m, extend s (fun i => z i n) (fun _ => false)⟩
  refine ⟨c,sub (fun i hi => ite_eq_left hi),?_⟩
  intro x hx
  have eq : code c ∘ x = overwrite (fun i => bits k (code c (x i))) z := by
    funext i n
    by_cases h : n < k
    · simp [overwrite,h,bits]
    · have ce : c n = ⟨m, extend s (fun i => z i n) (fun _ => false)⟩ := ite_eq_right h
      simp only [comp_apply,overwrite,dite_eq_right h,code]
      rw [ce]
      change extend s (fun i => z i n) (fun _ => false) (bits m (x i)) = z i n
      rw [hx i,hs.extend_apply]
  rw [eq]
  exact hz _



/-- Finite sets of distinct streams already differ on finite prefixes. -/
private theorem separate (x : ι → C) (hx : Injective x) :
    ∃ m, Injective (fun i => bits m (x i)) := by
  obtain ⟨k,hk⟩ := (Set.finite_range (fun p : ι × ι => firstDiff (x p.1) (x p.2))).bddAbove
  refine ⟨k+1,fun i j h => ?_⟩
  by_contra ne
  have hle : firstDiff (x i) (x j) ≤ k := hk (Set.mem_range_self (i,j))
  exact apply_firstDiff_ne (hx.ne ne) (congrFun h ⟨_,Nat.lt_succ_of_le hle⟩)

/-- The Mycielski step for any residual set of finite tuples. -/
private theorem generic_tuple {S : Set (ι → C)} (hS : S ∈ residual _) :
    ∀ᶠ a in residual Space, ∀ x : ι → C, Injective x → code a ∘ x ∈ S := by
  obtain ⟨D,ho,hd,hc,sub⟩ := mem_residual_iff.mp hS
  have all : ∀ᶠ a in residual Space, ∀ U ∈ D, ∀ m : ℕ, ∀ s : ι → Fin m → Bool,
      Injective s → a ∈ covers s U := by
    refine (eventually_countable_ball hc).mpr fun U hU =>
      eventually_countable_forall.mpr fun m => eventually_all.mpr fun s => ?_
    by_cases hs : Injective s
    · exact (show ∀ᶠ a in residual Space, a ∈ covers s U from
        residual_of_dense_open (open_covers s (ho U hU)) (dense_covers s hs (ho U hU) (hd U hU))).mono
          fun _ ha _ => ha
    · exact Eventually.of_forall fun _ h => (hs h).elim
  refine all.mono fun a ha x hx => sub (mem_sInter.mpr fun U hU => ?_)
  obtain ⟨m,hm⟩ := separate x hx
  exact ha U hU m _ hm x fun _ => rfl

private theorem avoid_point (x : C) : IsMeagre ({x} : Set C) := by
  apply residual_of_dense_open isClosed_singleton.isOpen_compl
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨y,hy⟩
  obtain ⟨_,⟨b,k,rfl⟩,_,sub⟩ :=
    (isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hy hU
  refine ⟨update b k (!x k),sub (update_mem_cylinder _ _ _),?_⟩
  intro h
  change update b k (!x k) = x at h
  have e := congrFun h k
  simp at e

private def axes : (Option ι → C) ≃ₜ ((ι → C) × C) where
  toFun w := (w ∘ some, w none)
  invFun p t := Option.elim t p.2 p.1
  left_inv w := by funext t; cases t <;> rfl
  right_inv p := rfl
  continuous_toFun := (continuous_pi fun i => continuous_apply (some i)).prodMk
    (continuous_apply none)
  continuous_invFun := continuous_pi fun t => by
    cases t with
    | none => exact continuous_snd
    | some i => exact (continuous_apply i).comp continuous_fst

/-- Kuratowski–Ulam applies to a Borel graph because each section is a singleton. -/
private theorem avoid_graph {F : (ι → C) → C} (hF : Measurable F) :
    ∀ᶠ a in residual Space, ∀ x : Option ι → C, Injective x →
      code a (x none) ≠ F (code a ∘ x ∘ some) := by
  let G := {p : (ι → C) × C | p.2 = F p.1}
  have hg : MeasurableSet G := measurableSet_eq_fun measurable_snd (hF.comp measurable_fst)
  have hm : IsMeagre G := hg.baireMeasurableSet.isMeagre_of_forall_isMeagre_curry_left
    fun x => avoid_point (F x)
  exact generic_tuple (hm.preimage_of_isOpenMap axes.continuous axes.isOpenMap)


/-- Allow repetitions by reindexing a tuple by the finite set of values
that it actually uses. All such substitution patterns are countable. -/
private theorem avoid_repeats {n : ℕ} {F : (Fin n → C) → C} (hF : Measurable F) :
    ∀ᶠ a in residual Space, ∀ (x : C) (y : Fin n → C), (∀ j, x ≠ y j) →
      code a x ≠ F (code a ∘ y) := by
  have all : ∀ᶠ a in residual Space, ∀ k : ℕ, ∀ r : Fin n → Fin k, ∀ z : Option (Fin k) → C,
      Injective z → code a (z none) ≠ F ((code a ∘ z ∘ some) ∘ r) := by
    refine eventually_countable_forall.mpr fun k => eventually_all.mpr fun r => ?_
    exact avoid_graph (F := fun v : Fin k → C => F (v ∘ r))
      (hF.comp (Measurable.of_eval fun j => measurable_pi_apply (r j)))
  refine all.mono fun a ha x y omitX => ?_
  let : Finite (Set.range y) := (Set.finite_range y).to_subtype
  obtain ⟨k,⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range y)
  let r (j : Fin n) := e ⟨y j,Set.mem_range_self j⟩
  let z (i : Option (Fin k)) := Option.elim i x (fun j => (e.symm j).val)
  have ne (i : Fin k) : x ≠ (e.symm i).val := by
    obtain ⟨j,hj⟩ := (e.symm i).property
    exact hj ▸ omitX j
  have inj : Injective z := by
    rintro (_|i) (_|j) h
    · rfl
    · exact (ne j h).elim
    · exact (ne i h.symm).elim
    · exact congrArg some (e.symm.injective (Subtype.ext h))
  have eq : (code a ∘ z ∘ some) ∘ r = code a ∘ y := by
    funext j
    simp [r,z]
  exact eq ▸ ha k r z inj

/-- Continuous independent coding for countably many Borel operations of
arbitrary finite arity, including constants and repeated arguments. -/
theorem independent {K : Type} [Countable K] (n : K → ℕ)
    (F : ∀ k, (Fin (n k) → C) → C) (hF : ∀ k, Measurable (F k)) :
    ∃ ρ : C → C, Continuous ρ ∧ Injective ρ ∧
      ∀ k (x : C) (y : Fin (n k) → C), (∀ j, x ≠ y j) → ρ x ≠ F k (ρ ∘ y) := by
  have avoid : ∀ᶠ a in residual Space, ∀ k (x : C) (y : Fin (n k) → C),
      (∀ j, x ≠ y j) → code a x ≠ F k (code a ∘ y) :=
    eventually_countable_forall.mpr fun k => avoid_repeats (hF k)
  have diff := avoid_repeats (F := fun v : Fin 1 → C => v 0) (measurable_pi_apply 0)
  obtain ⟨a,ha,hd⟩ := (dense_of_mem_residual (avoid.and diff)).nonempty
  refine ⟨code a,cont_code.comp (continuous_const.prodMk continuous_id),?_,ha⟩
  intro x y h
  by_contra ne
  exact hd x (fun _ => y) (fun _ => ne) h

/-- Marker, Lemma 2.7. Applying the construction to the term operations
gives a perfect set independent under the entire generated closure. -/
theorem independent_closure {K : Type} [Countable K] (n : K → ℕ)
    (F : ∀ k, (Fin (n k) → C) → C) (hF : ∀ k, Measurable (F k)) :
    ∃ ρ : C → C, Continuous ρ ∧ Injective ρ ∧ Perfect (range ρ) ∧
      ∀ S ⊆ range ρ, clF n F S ∩ range ρ = S := by
  obtain ⟨J,hJ,m,g,hg,ht⟩ := terms n F hF
  obtain ⟨ρ,hc,hi,avoid⟩ := independent m g hg
  refine ⟨ρ,hc,hi,⟨(isCompact_range hc).isClosed,preperfect_iff_nhds.mpr ?_⟩,?_⟩
  · rintro _ ⟨x,rfl⟩ U hU
    obtain ⟨V,hV,vo,hx⟩ := mem_nhds_iff.mp (hc.continuousAt hU)
    obtain ⟨y,hy,ne⟩ := (dense_of_mem_residual (avoid_point x)).inter_open_nonempty V vo ⟨x,hx⟩
    exact ⟨ρ y,⟨hV hy,mem_range_self y⟩,hi.ne ne⟩
  · intro S hS
    apply Set.Subset.antisymm _ (Set.subset_inter (subset_clF n F S) hS)
    rintro _ ⟨h,⟨x,rfl⟩⟩
    obtain ⟨j,v,hv,he⟩ := (ht S _).mp h
    obtain ⟨y,hy⟩ := Classical.axiomOfChoice (fun i => hS (hv i))
    have eq : ρ ∘ y = v := funext hy
    by_contra hx
    have omitX (i : Fin (m j)) : x ≠ y i := by
      intro e
      exact hx (by rw [e,hy i]; exact hv i)
    exact avoid j x y omitX (by rw [eq,he])

end IU.Ch5.Marker

#print axioms IU.Ch5.Marker.independent
#print axioms IU.Ch5.Marker.independent_closure
