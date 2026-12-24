import IUPrintedArrowRankPartitionsStock
import IUPrintedArrowPaddingStock
import IUPrintedArrowTestCompressionStock
import IUPrintedArrowSufficiencyStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order MeasureTheory
open ErasureNames DegreeOrdinal Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 5800000
variable {a : Ordinal.{u}} {X : Type v} [MeasurableSpace X]
variable (p : ℕ) (A : DegreeCNF a) (F : X→X→Prop)

theorem arrowNatMultiple_zero : arrowNaturalMultiple p (0 : Ordinal.{u})=0 := by
  rw [arrowNaturalMultiple,show arrowCanon (0 : Ordinal.{u})=[] from
    (arrowCanon_sums (List.Pairwise.nil : ([] : List Ordinal.{u}).Pairwise (·≥·)))]
  rfl

theorem arrowHeight_pos (hp : 0<p) (ha : 0<a) : 0<arrowHeight p a := by
  by_contra! hn
  have hz : arrowHeight p a=0 := le_antisymm hn zero_le
  have hh := arrowHeight_ge_scaled p hp a
  rw [hz,arrowNatMultiple_zero p] at hh
  exact ha.not_ge hh

theorem arrowGamma_pos (h : arrowExceptional p A) : 0<arrowGamma p A := by
  by_contra! hn
  have hz : arrowGamma p A=0 := le_antisymm hn zero_le
  have hh : sums A.exponents=arrowNaturalMultiple p (arrowGamma p A) :=
    (arrowHeight_divisible_head p A h.1).1
  rw [hz,arrowNatMultiple_zero p] at hh
  exact h.2.1.ne' hh

theorem arrowGamma_lt_height (hp : 0<p) (h : arrowExceptional p A) :
    arrowGamma p A<arrowHeight p a := by
  have hn : 0<A.tail := by
    by_contra! hn
    have hz : A.tail=0 := Nat.eq_zero_of_le_zero hn
    have hh := h.2.2
    simp [hz] at hh
  rw [(arrowHeight_divisible_head p A h.1).2]
  apply lt_add_of_pos_right
  simpa only [Nat.cast_zero] using (Nat.cast_lt (α:=Ordinal.{u})).mpr (arrow_tail_ceil_pos hn hp)

def arrowSmoothRaw (b : Ordinal.{u}) (z : Cantor.carrier) : RawPlacementPresentation b :=
  fun r _ P=>if r.1=0 then decide (P.2=[] ∧ z P.1=true) else singletonChunk (0,[]) P

theorem arrowSmoothRaw_measurable (b : Ordinal.{u}) : Measurable (arrowSmoothRaw b) := by
  refine Measurable.of_eval fun r=>Measurable.of_eval fun i=>Measurable.of_eval fun P=>?_
  by_cases hr : r.1=0
  · simp only [arrowSmoothRaw,ite_eq_left hr]
    by_cases hP : P.2=[]
    · simpa [hP] using (measurable_pi_apply P.1 : Measurable (fun x : Cantor.carrier=>x P.1))
    · simp [hP,measurable_const]
  · simp only [arrowSmoothRaw,ite_eq_right hr]
    exact measurable_const

theorem arrowSmoothRaw_equiv {b : Ordinal.{u}} (hb : 0<b) (x y : Cantor.carrier) :
    x=y ↔ PlacementEq (arrowSmoothRaw b x) (arrowSmoothRaw b y) := by
  refine ⟨fun h=>?_,?_⟩
  · subst y
    intro r
    exact ⟨fun i=>⟨i,letterEq_refl _ _ _⟩,fun i=>⟨i,letterEq_refl _ _ _⟩⟩
  · intro h
    let z : Rank b := ⟨0,hb⟩
    have zz : IsEmpty (Before z) := ⟨fun q=>not_lt_zero q.2⟩
    obtain ⟨j,hj⟩ := (h z).1 0
    have he := (placementLetter_first_iff_bits zz (arrowSmoothRaw b x) (arrowSmoothRaw b y) 0 j).mp hj
    funext n
    have hh := congrFun he n
    change (if z.1=0 then decide (([] : List (PlacementReference z))=[] ∧ x n=true)
        else singletonChunk (0,[]) (n,[])) =
      (if z.1=0 then decide (([] : List (PlacementReference z))=[] ∧ y n=true)
        else singletonChunk (0,[]) (n,[])) at hh
    have hz : z.1=0 := rfl
    apply Bool.eq_iff_iff.mpr
    simpa only [hz,ite_true,true_and,decide_eq_true_eq,decide_eq_decide] using hh

theorem arrowSmoothRaw_incomparable {b : Ordinal.{u}} (x y : Cantor.carrier) (r : Rank b)
    (h : PlacementFirstDifference (arrowSmoothRaw b x) (arrowSmoothRaw b y) r) :
    ¬PlacementRosterLe (arrowSmoothRaw b x) (arrowSmoothRaw b y) r ∧
      ¬PlacementRosterLe (arrowSmoothRaw b y) (arrowSmoothRaw b x) r := by
  have constant (x y : Cantor.carrier) (i j k l : ℕ)
      (h : placementLetterEq (arrowSmoothRaw b x) (arrowSmoothRaw b y) r i j) :
      placementLetterEq (arrowSmoothRaw b x) (arrowSmoothRaw b y) r k l := by
    rw [placementLetterEq_unfold] at h ⊢
    exact h
  constructor
  · intro hxy
    obtain ⟨j,hj⟩ := hxy 0
    exact h.2 ⟨hxy,fun i=>⟨0,letterEq_flip _ _ _ _ _ (constant x y 0 j 0 i hj)⟩⟩
  · intro hyx
    obtain ⟨j,hj⟩ := hyx 0
    exact h.2 ⟨fun i=>⟨0,letterEq_flip _ _ _ _ _ (constant y x 0 j 0 i hj)⟩,hyx⟩

theorem arrowSmoothRaw_paths {b : Ordinal.{u}} (beta : Rank b) (h : beta.1≠0) :
    SourceUsesTypedPaths (lam:=beta) (fun _ _=>none) (range (arrowSmoothRaw b)) := by
  rintro _ ⟨x,rfl⟩ i
  refine ⟨⟨0,fun _=>0⟩,fun P=>?_⟩
  simp only [arrowSmoothRaw,ite_eq_right h,singletonChunk,decide_eq_true_eq,PlacementWord.asRecords,
    transferTypedTerm,Option.map_none,reduceCtorEq,false_and,exists_false,or_false,Nat.mul_zero]
  exact ⟨fun h=>⟨(congrArg Prod.fst h),(congrArg Prod.snd h)⟩,fun h=>Prod.ext h.1 h.2⟩

theorem arrowClassification_from_smooth (hp : 0<p) (ha : 0<a)
    (G : X→Cantor.carrier) (mG : Measurable G)
    (h : ∀ x y,F x y↔G x=G y) : ArrowRawClassification p A F := by
  let b := arrowHeight p a
  let g := arrowSmoothRaw b ∘ G
  refine ⟨g,(arrowSmoothRaw_measurable b).comp mG,
    fun x y=>(h x y).trans (arrowSmoothRaw_equiv (arrowHeight_pos p hp ha) (G x) (G y)),
    fun x y r=>arrowSmoothRaw_incomparable (G x) (G y) r,?_⟩
  intro he
  let q : Rank b := ⟨arrowGamma p A,arrowGamma_lt_height p A hp he⟩
  refine ⟨q,rfl,fun _ _=>none,?_⟩
  intro x hx
  exact arrowSmoothRaw_paths q (arrowGamma_pos p A he).ne' x (by rcases hx with ⟨t,rfl⟩; exact ⟨G t,rfl⟩)

theorem arrowClassification_from_padded {d : Ordinal.{u+1}} [Countable (Rank d)]
    (put : Rank d ↪o Rank (arrowHeight p a)) (G : X→RawPlacementPresentation d)
    (mG : Measurable G) (hr : ∀ x y,F x y↔PlacementEq (G x) (G y))
    (hi : ∀ x y r,PlacementFirstDifference (G x) (G y) r→
      ¬PlacementRosterLe (G x) (G y) r ∧ ¬PlacementRosterLe (G y) (G x) r)
    (ht : arrowExceptional p A→∃ beta : Rank (arrowHeight p a),beta.1=arrowGamma p A ∧
      ∃ schema : ℕ→ℕ→Option (Before beta),SourceUsesTypedPaths schema (arrowPad put '' range G)) :
    ArrowRawClassification p A F := by
  let g := arrowPad put ∘ G
  refine ⟨g,(arrowPad_measurable put).comp mG,fun x y=>(hr x y).trans (arrowPad_eq put (G x) (G y)),?_,?_⟩
  · intro x y t hf
    obtain ⟨r,rfl,h⟩ := arrowPad_first put (G x) (G y) t hf
    exact ⟨fun h'=> (hi x y r h).1 ((arrowPad_roster_at put _ _ r).mp h'),
      fun h'=> (hi x y r h).2 ((arrowPad_roster_at put _ _ r).mp h')⟩
  · simpa only [g,range_comp] using ht

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.arrowClassification_from_padded
