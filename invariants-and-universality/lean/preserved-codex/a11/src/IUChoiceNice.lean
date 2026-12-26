import IUChoiceDiagonal
import IUChoiceRank
import IUChoiceClosed

/-!
# Hardness of uniform choice

The analytic reduction sends a closed section to the complement of the
set eventually dominating one of its witnesses. The uniform version
diagonalizes against Borel selectors, following the choice transformation
of Todorčević and Vidnyánszky. A least-height witness replaces an appeal
to effective boundedness. The construction of a selector for a positive
parameter uses a canonical Borel family of simulations.
-/
open Set MeasureTheory GH IUGHClosedDomination
namespace IUA11.Choice
set_option synthInstance.maxSize 4096

variable {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem nice_hard (Φ : Set X → Set Y) (empty : Φ univ = ∅)
    (a : X → Par) (ha : Measurable a) (c : Par → Y) (hc : Measurable c)
    (hgood : ∀ w B, B ⊆ GH.D a w → c w ∈ Φ B)
    {A : Set Par} (hA : AnalyticSet A) :
    ∃ (B : Par → Set X) (D : Set (Par × Y)), Joint B ∧ AnalyticSet D ∧
      (∀ p y, (p,y) ∈ D → y ∈ Φ (B p)) ∧
      ∀ p, (p ∈ A ↔ ∃ y, (p,y) ∈ D) ∧ (p ∈ A ↔ (Φ (B p)).Nonempty) := by
  obtain ⟨F,hF,hp⟩ := closed_projection hA
  obtain ⟨mb,hn,hy⟩ := closed_domination F hF a ha
  let f (p : Par × Par) := (p.1,c p.2)
  have mf : Measurable f := measurable_fst.prodMk (hc.comp measurable_snd)
  refine ⟨sectionB F a,f '' F,mb,hF.measurableSet.analyticSet_image mf,?_,?_⟩
  · rintro t y ⟨⟨p,w⟩,hw,he⟩
    have hp : p = t := congrArg Prod.fst he
    have hy' : c w = y := congrArg Prod.snd he
    rw [← hp,← hy']
    exact hgood _ _ (hy p w hw)
  intro p
  rw [hp]
  refine ⟨⟨fun ⟨w,hw⟩ => ⟨c w,(p,w),hw,rfl⟩,?_⟩,
    ⟨fun ⟨w,hw⟩ => ⟨c w,hgood _ _ (hy p w hw)⟩,?_⟩⟩
  · rintro ⟨y,⟨s,w⟩,hw,he⟩
    have eq : s = p := congrArg Prod.fst he
    exact ⟨w,eq ▸ hw⟩
  · intro h
    by_contra he
    rw [hn p he,empty] at h
    exact not_nonempty_empty h

variable {T : Type} [TopologicalSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T]

theorem hard [Nonempty Y] (Φ : Set X → Set Y) (empty : Φ univ = ∅)
    (a : X → Par) (ha : Measurable a) (c : Par → Y) (hc : Measurable c)
    (hgood : ∀ w B, B ⊆ GH.D a w → c w ∈ Φ B)
    (hphi : ∀ B : Par → Set X, Joint B → AnalyticSet {p : Par × Y | p.2 ∉ Φ (B p.1)})
    {A : Set T} (hA : Sigma12 A) :
    ∃ C : T → Par → Set X, MeasurableSet {p : T × Par × X | p.2.2 ∈ C p.1 p.2.1} ∧
      ∀ t, t ∈ A ↔ ∃ g : Par → Y, Measurable g ∧ ∀ s, g s ∈ Φ (C t s) := by
  cases isEmpty_or_nonempty T with
  | inl h => exact ⟨fun _ _ => ∅,MeasurableSet.empty,fun t => isEmptyElim t⟩
  | inr h =>
    obtain ⟨H,hH,hA⟩ := hA
    obtain ⟨R,mR,hR⟩ := coanalytic_rel hH
    have mem (t : T) : t ∈ A ↔ ∃ u, WellFounded (R (t,u)) := by
      simp only [hA,hR]
    have := par_large
    have : Uncountable (Par × Reln) := Function.Injective.uncountable
      (f := fun p : Par => (p,fun (_ _ : Node) => False)) (fun _ _ h => congrArg Prod.fst h)
    obtain ⟨F,d,hF,md,prog⟩ := program (E := T × Par) (W := Par × Reln)
    obtain ⟨mb,hn,hy⟩ := closed_domination F hF a ha
    let B := sectionB F a
    let Q (z : Par × T × Par) := Φ (B (d z.1 z.2))
    have hQ : AP (fun p : (Par × T × Par) × Y => p.2 ∉ Q p.1) :=
      (AP.ofAnalytic (hphi B mb)).pre ((md.comp measurable_fst).prodMk measurable_snd)
    obtain ⟨P,mP,hP,diag⟩ := diagonal Q (fun z => z.2.2) measurable_snd.snd hQ
    -- A closed witness at (q,t,s) expresses a simulation from some
    -- candidate relation for t to the diagonal test at (q,t,s).
    let L := {p : Par × (T × Par) × (Par × Reln) |
      Compare (R (p.2.1.1,p.2.2.1)) (P (p.1,p.2.1)) p.2.2.2}
    have mL : MeasurableSet L := by
      apply compare_meas
      · exact fun i j => (mR i j).preimage
          (measurable_snd.fst.fst.prodMk measurable_snd.snd.fst)
      · exact fun i j => (mP i j).preimage (measurable_fst.prodMk measurable_snd.fst)
      · exact fun _ _ => measurableSet_setOfPred.mpr measurable_snd.snd.snd.eval.eval
    obtain ⟨q,k,mk,decode,encode⟩ := prog L mL
    let C (t : T) (s : Par) := B (d q (t,s))
    have mB : MeasurableSet {p : Par × X | p.2 ∈ B p.1} := mb
    have mC : MeasurableSet {p : T × Par × X | p.2.2 ∈ C p.1 p.2.1} :=
      mB.preimage ((md.comp (measurable_const.prodMk
        (measurable_fst.prodMk measurable_snd.fst))).prodMk measurable_snd.snd)
    have below (t : T) (s : Par) (hs : WellFounded (P (q,t,s))) :
        ∃ v, ∃ hv : WellFounded (R (t,v)), height hv ≤ height hs := by
      have ex : ∃ w, (d q (t,s),w) ∈ F := by
        by_contra no
        have ne : (Φ (sectionB F a (d q (t,s)))).Nonempty := hP (q,t,s) hs
        rw [hn _ no,empty] at ne
        exact not_nonempty_empty ne
      obtain ⟨w,hw⟩ := ex
      obtain ⟨⟨v,M⟩,h⟩ := decode (t,s) w hw
      have cmp : Compare (R (t,v)) (P (q,t,s)) M := h
      exact ⟨v,cmp.wf hs,cmp.height_le _ _⟩
    refine ⟨C,mC,fun t => ?_⟩
    rw [mem]
    constructor
    · intro ht
      obtain ⟨u,hu,least⟩ := least_wf (T := fun v => R (t,v)) ht
      let S (s : Par) := P (q,t,s)
      have mS (i j) : MeasurableSet {s | S s i j} :=
        (mP i j).preimage (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have cmp (s) : Compare (R (t,u)) (S s) (Sim (R (t,u)) (S s)) := by
        apply compare_canonical hu
        intro hs
        obtain ⟨v,hv,le⟩ := below t s hs
        exact (least v hv).trans le
      let v (s : Par) := (u,Sim (R (t,u)) (S s))
      have mv : Measurable v := measurable_const.prodMk (measurable_sim hu mS)
      refine ⟨fun s => c (k ((t,s),v s)),
        hc.comp (mk.comp ((measurable_const.prodMk measurable_id).prodMk mv)),?_⟩
      intro s
      exact hgood _ _ (hy _ _ (encode (t,s) (v s) (cmp s)))
    · rintro ⟨g,mg,hg⟩
      obtain ⟨s,hs⟩ := diag g mg
      obtain ⟨v,hv,_⟩ := below t s (hs (q,t,s) rfl (hg s))
      exact ⟨v,hv⟩

end IUA11.Choice
