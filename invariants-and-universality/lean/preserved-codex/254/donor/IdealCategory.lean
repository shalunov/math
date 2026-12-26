import ClassifiableGalvin
import TauKU
import Mathlib.SetTheory.Ordinal.Basic

namespace IdealCategory

abbrev C := ℕ → Bool

/- Repeat each differing coordinate for every dense open requirement, as in
ClassifiablePullback. The image lies in the given V via the supplied chart. -/
open Set Filter PiNat Function in
theorem mycielski {V : Type} [TopologicalSpace V] (e : V ≃ₜ C)
    {G : Set V} {S : Set (V × V)} (hg : G ∈ residual V) (hm : IsMeagre S) :
    ∃ f : C → V, Continuous f ∧ Injective f ∧ (∀ x, f x ∈ G) ∧
      ∀ x y, x ≠ y → (f x,f y) ∉ S := by
  have off : {p : C × C | p.1 ≠ p.2} ∈ residual (C × C) := by
    apply residual_of_dense_open (isOpen_ne_fun continuous_fst continuous_snd)
    apply dense_iff_inter_open.mpr
    rintro W hW ⟨⟨x,y⟩,hxy⟩
    obtain ⟨U,_,hU,_,hx,hy,sub⟩ := isOpen_prod_iff.mp hW x y hxy
    obtain ⟨_,⟨a,n,rfl⟩,_,subU⟩ :=
      (isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx hU
    refine ⟨(update a n (!y n), y), sub ⟨subU (update_mem_cylinder _ _ _), hy⟩, ?_⟩
    intro he
    have h := congrFun (show update a n (!y n) = y from he) n
    simp at h
  have gg : G ×ˢ G ∈ residual (V × V) := by
    change (Prod.fst ⁻¹' G ∩ Prod.snd ⁻¹' G) ∈ residual (V × V)
    exact inter_mem (tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst hg)
      (tendsto_residual_of_isOpenMap continuous_snd isOpenMap_snd hg)
  let b := e.symm.prodCongr e.symm
  have hp : b ⁻¹' ((G ×ˢ G) ∩ Sᶜ) ∈ residual (C × C) :=
    tendsto_residual_of_isOpenMap b.continuous b.isOpenMap (inter_mem gg hm)
  obtain ⟨T,sub,hT,dT⟩ := mem_residual.mp (inter_mem off hp)
  obtain ⟨U,hU,rfl⟩ := isGδ_iff_eq_iInter_nat.mp hT
  let D (n : ℕ) := U (Nat.unpair n).2
  have ho (n : ℕ) : IsOpen (D n) := hU _
  have hd (n : ℕ) : Dense (D n) := dT.mono (iInter_subset U _)
  obtain ⟨ψ,cψ,hit,_⟩ := TauCeti.exists_continuous_odometerRel_hom_orientedHJ
    (J := univ) (fun r => ⟨r,mem_univ _,List.prefix_rfl,List.prefix_rfl⟩) ho hd
  let r (x : C) (n : ℕ) := x (Nat.unpair n).1
  let f := ψ ∘ r
  have cf : Continuous f := cψ.comp (continuous_pi fun n => continuous_apply (Nat.unpair n).1)
  have H (x y : C) (hne : x ≠ y) : f x ≠ f y ∧
      (e.symm (f x) ∈ G ∧ e.symm (f y) ∈ G) ∧ (e.symm (f x),e.symm (f y)) ∉ S := by
    refine sub (a := (f x,f y)) (mem_iInter.mpr fun k => ?_)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have h : r x (Nat.pair i k) ≠ r y (Nat.pair i k) := by
      simpa only [r,Nat.unpair_pair] using hi
    simpa only [D,Nat.unpair_pair,f,Function.comp_apply] using hit (Nat.pair i k) (r x) (r y) h
  refine ⟨e.symm ∘ f,e.symm.continuous.comp cf,e.symm.injective.comp ?_,?_,
    fun x y h => (H x y h).2.2⟩
  · exact fun x y h => Classical.byContradiction fun ne => (H x y ne).1 h
  · intro x
    obtain ⟨y,hy⟩ := exists_ne x
    exact (H x y hy.symm).2.1.1

/-- Restrict the remaining colors to the very injection returned for color zero. -/
theorem finiteGalvin (n : ℕ) (R : Fin n → C × C → Prop)
    (m : ∀ i, MeasurableSet (R i))
    (s : ∀ i x y, x ≠ y → (R i (x,y) ↔ R i (y,x)))
    (cover : ∀ x y, x ≠ y → ∃ i, R i (x,y)) :
    ∃ i, ∃ f : C → C, Continuous f ∧ Function.Injective f ∧
      ∀ x y, x ≠ y → R i (f x,f y) := by
  induction n with
  | zero =>
    obtain ⟨i, _⟩ := cover (fun _ => false) (fun _ => true)
      (fun h => absurd (congrFun h 0) (by decide : false ≠ true))
    exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨f, cf, hf, t, ht⟩ :=
      InvariantsUniversality.HomogeneousHost.cantor_pair_galvin (R 0) (m 0) (s 0)
    by_cases h : t
    · exact ⟨0, f, cf, hf, fun x y ne => (ht x y ne).mpr h⟩
    have rest (x y : C) (ne : x ≠ y) : ∃ j : Fin n, R j.succ (f x,f y) := by
      obtain ⟨i, hi⟩ := cover (f x) (f y) (hf.ne ne)
      cases i using Fin.cases with
      | zero => exact (h ((ht x y ne).mp hi)).elim
      | succ j => exact ⟨j, hi⟩
    obtain ⟨j, g, cg, hg, H⟩ := ih (fun j p => R j.succ (f p.1,f p.2))
      (fun j => (m j.succ).preimage
        ((cf.measurable.comp measurable_fst).prodMk (cf.measurable.comp measurable_snd)))
      (fun j x y ne => s j.succ _ _ (hf.ne ne)) rest
    exact ⟨j.succ, f ∘ g, cf.comp cg, hf.comp hg, H⟩

open Set Filter Function TopologicalSpace Topology

abbrev Rank := {ξ : Ordinal.{0} // ξ.card ≤ Cardinal.aleph0}
abbrev X (J : Set ℕ) := (J × ℕ) → C
abbrev Tail (a : ℕ ↪o ℕ) := {v : C // ∀ i, i ∉ range a → v i = false}

instance {a : ℕ ↪o ℕ} : Sub (Tail a) where
  sub u t := ⟨fun i => u.val i ^^ t.val i, fun i hi => by
    simp [u.property i hi, t.property i hi]⟩

variable {J : Set ℕ} {K Y : Type} {n : ℕ}

def move {a : ℕ ↪o ℕ} (c : J × ℕ) (d : X J × K) (t : Tail a) : X J × K :=
  (update d.1 c (fun i => d.1 c i ^^ t.val i), d.2)

/-- K contains just the other slots. The chart reads the designated tail in order. -/
structure Stage (J : Set ℕ) (K : Type) where
  columns : J = {0} ∨ J = univ
  cell : J × ℕ
  a : ℕ ↪o ℕ
  chart : Tail a ≃ₜ C
  read : ∀ t k, chart t k = t.val (a k)
  base : Set (X J × K)
  stable : ∀ d ∈ base, ∀ t : Tail a, move cell d t ∈ base

abbrev Stage.D (s : Stage J K) := ↥s.base
abbrev Stage.V (s : Stage J K) := Tail s.a

instance (s : Stage J K) : HAdd s.D s.V s.D where
  hAdd d t := ⟨move s.cell d.val t, s.stable _ d.property t⟩

/-- A is the current target neighborhood intersected with the participating
column sections at the indicated rank. Finite translates use the same ideal I x. -/
structure Bank (s : Stage J K) (Y : Type) (n : ℕ) where
  A : Rank → Fin n → s.D → Set Y
  I : X J → Set (Set Y)

namespace Bank

variable {s : Stage J K} (B : Bank s Y n) (ξ : Rank)

def good (d : s.D) : Set s.V :=
  {t | ∀ i, B.A ξ i (d+t) ∉ B.I d.val.1}

def test (d : s.D) (t u : s.V) (i : Fin n) : Prop :=
  B.A ξ i (d+t) ∩ B.A ξ i (d+u) ∉ B.I d.val.1

def first (d : s.D) (i : Fin n) : Set (s.V × s.V) :=
  {p | ¬B.test ξ d p.1 p.2 i ∧ ∀ j < i, B.test ξ d p.1 p.2 j}

def success (d : s.D) : Set (s.V × s.V) :=
  {p | ∀ i, B.test ξ d p.1 p.2 i}

def joint : Set (s.D × s.V × s.V) := {p | p.2 ∈ B.success ξ p.1}

def fresh : Set (s.D × s.V) :=
  {p | ∀ i, B.A ξ i p.1 ∩ B.A ξ i (p.1+p.2) ∉ B.I p.1.val.1}

structure Coloring (d : s.D) : Prop where
  borel : ∀ i, MeasurableSet (B.first ξ d i)
  cover : ∀ p, p ∉ B.success ξ d → ∃ i, p ∈ B.first ξ d i

theorem thin (d : s.D) (h : B.Coloring ξ d) (hg : B.good ξ d ∈ residual s.V)
    (hm : IsMeagre (B.success ξ d)) :
    ∃ f : C → s.V, Continuous f ∧ Injective f ∧ (∀ x, f x ∈ B.good ξ d) ∧
      ∀ x y, x ≠ y → ∃ i, (f x,f y) ∈ B.first ξ d i := by
  obtain ⟨f,c,j,g,r⟩ := mycielski s.chart hg hm
  exact ⟨f,c,j,g,fun x y ne => h.cover _ (r x y ne)⟩

variable [TopologicalSpace K]

structure Inputs : Prop where
  individual : ∀ i, BaireMeasurableSet {p : s.D × s.V | B.A ξ i (p.1+p.2) ∉ B.I p.1.val.1} ∧
    (∀ᵇ d : s.D, ∀ᵇ t : s.V, B.A ξ i (d+t) ∉ B.I d.val.1)
  pairs : ∀ i, BaireMeasurableSet
    {p : s.D × s.V × s.V | B.test ξ p.1 p.2.1 p.2.2 i}
  colors : ∀ d, B.Coloring ξ d
  ccc : ∀ d i (f : C → s.V), Continuous f → Injective f →
    (∀ x, B.A ξ i (d+f x) ∉ B.I d.val.1) →
    (∀ x y, x ≠ y → ¬B.test ξ d (f x) (f y) i) → False

theorem atBase (h : B.Inputs ξ) (d : s.D) (hg : B.good ξ d ∈ residual s.V) :
    ¬IsMeagre (B.success ξ d) := by
  intro hm
  obtain ⟨f,c,j,g,r⟩ := B.thin ξ d (h.colors d) hg hm
  let R (i : Fin n) (p : C × C) := (f p.1,f p.2) ∈ B.first ξ d i
  have m (i) : MeasurableSet (R i) :=
    ((h.colors d).borel i).preimage
      ((c.measurable.comp measurable_fst).prodMk (c.measurable.comp measurable_snd))
  have sym (i x y) (_ : x ≠ y) : R i (x,y) ↔ R i (y,x) := by
    simp only [R, first, mem_ofPred_eq, test, inter_comm]
  obtain ⟨i,k,ck,jk,hk⟩ := finiteGalvin n R m sym r
  exact h.ccc d i (f ∘ k) (c.comp ck) (j.comp jk) (fun x => g (k x) i)
    (fun x y ne => (hk x y ne).1)

theorem sections (h : B.Inputs ξ) : ∀ᵇ d : s.D, ¬IsMeagre (B.success ξ d) := by
  exact (eventually_all.mpr (fun i => (h.individual i).2)).mono fun d hd =>
    B.atBase ξ h d (eventually_all.mpr hd)

variable [Nonempty s.D] [BaireSpace s.D]

theorem joint_nonmeager (h : B.Inputs ξ) : ¬IsMeagre (B.joint ξ) := by
  have bp : BaireMeasurableSet (B.joint ξ) := by
    change BaireMeasurableSet {p : s.D × s.V × s.V | ∀ i, B.test ξ p.1 p.2.1 p.2.2 i}
    rw [ofPred_forall]
    exact BaireMeasurableSet.iInter h.pairs
  intro hm
  let : SecondCountableTopology (s.V × s.V) := (s.chart.prodCongr s.chart).secondCountableTopology
  have bad := bp.eventually_isMeagre_curry_left_iff_isMeagre.mpr hm
  obtain ⟨d,hn,hm'⟩ := (dense_of_mem_residual ((B.sections ξ h).and bad)).nonempty
  exact hn hm'

/-- The previously checked change of variables enters only here. -/
structure Change where
  Φ : (s.D × s.V × s.V) ≃ₜ s.D × s.V × s.V
  formula : ∀ d t u, Φ (d,t,u) = (d+t,t,u-t)
  carry : ∀ d t u, (d,t,u) ∈ B.joint ξ ↔ (d+t,u-t) ∈ B.fresh ξ

theorem fixedRank (h : B.Inputs ξ) (e : B.Change ξ) :
    e.Φ '' B.joint ξ = {q | (q.1,q.2.2) ∈ B.fresh ξ} ∧ ¬IsMeagre (B.fresh ξ) := by
  have image : e.Φ '' B.joint ξ = {q | (q.1,q.2.2) ∈ B.fresh ξ} := by
    ext q
    obtain ⟨⟨d,t,u⟩,rfl⟩ := e.Φ.surjective q
    rw [e.Φ.injective.mem_set_image, e.formula]
    exact e.carry d t u
  refine ⟨image, fun hm => B.joint_nonmeager ξ h ?_⟩
  rw [← e.Φ.preimage_image (B.joint ξ), image]
  apply IsMeagre.preimage_of_isOpenMap e.Φ.continuous e.Φ.isOpenMap
  -- Reorder (d',t,v) as ((d',v),t) to expose the unread cylinder.
  let swap := ((Homeomorph.refl s.D).prodCongr (Homeomorph.prodComm s.V s.V)).trans
    (Homeomorph.prodAssoc s.D s.V s.V).symm
  have cyl := hm.prod_left (univ : Set s.V)
  refine (cyl.preimage_of_isOpenMap swap.continuous swap.isOpenMap).mono ?_
  rintro ⟨d,t,v⟩ hp
  change ((d,v),t) ∈ (B.fresh ξ ×ˢ (univ : Set s.V))
  exact ⟨hp, mem_univ _⟩

end Bank
end IdealCategory
