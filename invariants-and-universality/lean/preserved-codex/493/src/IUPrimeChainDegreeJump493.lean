import IU743OriginalDiffuseMarginals
import IUPrimeChainWadgeOuter493
import IUChapter4HeadlineFiberTests
import Mathlib.Order.Antisymmetrization

/-! §4.9.3 (jp:jump), degree operation on the fixed original chain. -/
open Set MeasureTheory
namespace InvariantsUniversality.PrimeChain.Jump
open PrimeExtension Chapter1 Chapter4.FiberTests Transport.JointOptimalLaws
noncomputable section
universe u v w

structure ER where
  X : Type u
  [space : MeasurableSpace X]
  [standard : StandardBorelSpace X]
  r : Relation X
  eqv : Equivalence r
  graph : MeasurableSet {p : X × X | r p.1 p.2}

attribute [instance] ER.space ER.standard

instance erOrder : Preorder ER.{0} where
  le E F := Reduces E.r F.r
  le_refl _ := ⟨id, measurable_id, fun _ _ => Iff.rfl⟩
  le_trans _ _ _ := Reduces.trans

abbrev Degree := Antisymmetrization ER.{0} (· ≤ ·)

/-- One quotient suffices for presentations in all universes. -/
theorem small (E : ER.{u}) :
    ∃ F : ER.{0}, Reduces E.r F.r ∧ Reduces F.r E.r := by
  obtain ⟨S, m, ⟨e⟩⟩ := exists_subset_real_measurableEquiv E.X
  let _ := m.standardBorel
  let F : ER.{0} :=
    { X := S, r := fun x y => E.r (e.symm x) (e.symm y)
      eqv := ⟨fun _ => E.eqv.refl _, E.eqv.symm, E.eqv.trans⟩
      graph := E.graph.preimage ((e.symm.measurable.comp measurable_fst).prodMk
        (e.symm.measurable.comp measurable_snd)) }
  refine ⟨F, ⟨e, e.measurable, ?_⟩, e.symm, e.symm.measurable, fun _ _ => Iff.rfl⟩
  intro x y
  change E.r x y ↔ E.r (e.symm (e x)) (e.symm (e y))
  simp only [e.symm_apply_apply]

def deg (E : ER.{u}) : Degree := toAntisymmetrization _ (small E).choose

theorem deg_le {E : ER.{u}} {F : ER.{v}} : deg E ≤ deg F ↔ Reduces E.r F.r := by
  obtain ⟨i, j⟩ := (small E).choose_spec
  obtain ⟨k, l⟩ := (small F).choose_spec
  change Reduces (small E).choose.r (small F).choose.r ↔ _
  exact ⟨fun h => (i.trans h).trans l, fun h => (j.trans h).trans k⟩

theorem deg_eq {E : ER.{u}} {F : ER.{v}} :
    deg E = deg F ↔ Reduces E.r F.r ∧ Reduces F.r E.r := by
  rw [le_antisymm_iff, deg_le, deg_le]

theorem represented (d : Degree) : ∃ E : ER.{0}, deg E = d := by
  refine Antisymmetrization.induction_on (· ≤ ·) d fun E => ⟨E, ?_⟩
  exact (toAntisymmetrization_eq _ _ _).mpr (small E).choose_spec.symm

abbrev PrimeTo (E : ER.{u}) (F : ER.{v}) := AllHomomorphismsForce E.r F.r E.r

theorem prime_down {A : ER.{u}} {B : ER.{v}} {C : ER.{w}}
    (p : PrimeTo A B) (h : Reduces C.r B.r) : PrimeTo A C := by
  obtain ⟨r, mr, hr⟩ := h
  rintro f ⟨mf, hf⟩
  obtain ⟨z, g, mg, hg⟩ := p (r ∘ f) ⟨mr.comp mf, fun x y t => (hr _ _).mp (hf x y t)⟩
  exact ⟨z, fun x => ⟨(g x).val, (hr _ _).mpr (g x).property⟩,
    (measurable_subtype_coe.comp mg).subtype_mk, hg⟩

theorem prime_congr {A : ER.{u}} {E : ER.{v}} {F : ER.{w}}
    (p : PrimeTo A E) (h : deg F = deg A) : PrimeTo F E := by
  intro f hf
  obtain ⟨⟨i, mi, hi⟩, j, mj, hj⟩ := deg_eq.mp h
  obtain ⟨z, g, mg, hg⟩ := p (f ∘ j)
    ⟨hf.1.comp mj, fun x y t => hf.2 _ _ ((hj x y).mp t)⟩
  exact ⟨j z, fun x => ⟨j (g (i x)).val, (g (i x)).property⟩,
    (mj.comp (measurable_subtype_coe.comp (mg.comp mi))).subtype_mk,
    fun x y => ((hi x y).trans (hg _ _)).trans (hj _ _)⟩

/-- The original bank is fixed for the entire chain. -/
def D (i : CountableRank) : ER.{0} where
  X := Cantor
  r := (originalStage i).ideal.Rel
  eqv := (originalStage i).control.iseqv
  graph := (originalStage i).ideal.diff_code_borel (originalStage i).borel

theorem increasing : StrictMono (fun i => deg (D i)) := by
  intro i j h
  rw [lt_iff_le_not_ge, deg_le, deg_le]
  exact actualPrimeStage_strict (Classical.choice exists_primeEquivalenceCodeBank) h

theorem cofinal (d : Degree) : {i | d ≤ deg (D i)}.Nonempty := by
  obtain ⟨E, rfl⟩ := represented d
  obtain ⟨i, hi⟩ := actualPrimeStage_cofinal (Classical.choice exists_primeEquivalenceCodeBank)
    E.r E.graph E.eqv
  exact ⟨i, deg_le.mpr hi⟩

def a (d : Degree) : CountableRank := WellFoundedLT.min _ (cofinal d)

theorem least (d : Degree) : IsLeast {i | d ≤ deg (D i)} (a d) :=
  ⟨wellFounded_lt.min_mem _ (cofinal d), fun _ h => WellFoundedLT.min_le h⟩

theorem a_least (E : ER.{u}) :
    IsLeast {i | Reduces E.r (D i).r} (a (deg E)) :=
  ⟨deg_le.mp (least (deg E)).1, fun i h =>
    (least (deg E)).2 (show deg E ≤ deg (D i) from deg_le.mpr h)⟩

theorem a_mono : Monotone a :=
  fun _ _ h => (least _).2 (h.trans (least _).1)

theorem a_D (i : CountableRank) : a (deg (D i)) = i :=
  le_antisymm ((least (deg (D i))).2 (le_refl (deg (D i))))
    (increasing.le_iff_le.mp (least (deg (D i))).1)

def index (η : CountableRank) (d : Degree) := nextCountableRank (max (a d) η)
def J (η : CountableRank) (d : Degree) := D (index η d)
def jump (η : CountableRank) (d : Degree) : Degree := deg (J η d)

theorem index_val (η : CountableRank) (d : Degree) :
    (index η d).val = max (a d).val η.val + 1 :=
  Order.succ_eq_add_one (max (a d) η).val

theorem invariant (η : CountableRank) {E : ER.{u}} {F : ER.{v}}
    (h : Reduces E.r F.r) (k : Reduces F.r E.r) :
    a (deg E) = a (deg F) ∧ J η (deg E) = J η (deg F) := by
  rw [deg_eq.mpr ⟨h, k⟩]
  exact ⟨rfl, rfl⟩

theorem later (η : CountableRank) (d : Degree) : a d < index η d :=
  lt_of_le_of_lt (le_max_left _ η) (show max (a d) η < index η d from
    Order.lt_succ (max (a d) η).val)

theorem index_mono {η θ : CountableRank} {d e : Degree} (h : d ≤ e) (k : η ≤ θ) :
    index η d ≤ index θ e :=
  Order.succ_le_succ (show (max (a d) η).val ≤ (max (a e) θ).val from max_le_max (a_mono h) k)

theorem jump_mono (η : CountableRank) : Monotone (jump η) :=
  fun _ _ h => increasing.monotone (index_mono h (le_refl η))

theorem strict (η : CountableRank) (d : Degree) : d < jump η d :=
  lt_of_le_of_lt (least d).1 (increasing (later η d))

theorem strict_rel (η : CountableRank) (E : ER.{u}) :
    Reduces E.r (J η (deg E)).r ∧ ¬ Reduces (J η (deg E)).r E.r :=
  ⟨deg_le.mp (strict η (deg E)).le, fun h => (strict η (deg E)).not_ge (deg_le.mpr h)⟩

theorem predecessor {i j : CountableRank} (h : i < j) : PrimeTo (D j) (D i) := by
  rintro f ⟨mf, hf⟩
  let obs : Observation (fun _ : Unit => Cantor) (fun _ => (originalStage i).control)
      (originalStage j).control := ⟨fun _ => f, fun _ => mf, fun _ => hf⟩
  obtain ⟨z, m, r⟩ := (original_stage_both_classes.{0,0,0}
    (Classical.choice exists_primeEquivalenceCodeBank) j obs ()
    (.inl ⟨i, h, id, measurable_id, fun _ _ => Iff.rfl⟩)).2
  obtain ⟨e, me, _, ran, _, he⟩ := primeCompose_has_actual_column_copy
    (originalStage j).I (originalStage j).J m (.inl (not_isMeagre_of_mem_residual r))
  exact ⟨z, fun x => ⟨e x, (D i).eqv.symm (ran ⟨x, rfl⟩)⟩,
    me.measurable.subtype_mk, fun x y => (he x y).symm⟩

theorem prime (η : CountableRank) (E : ER.{u}) : PrimeTo (J η (deg E)) E :=
  prime_down (predecessor (later η (deg E))) (a_least E).1

/-- The output can also be presented on an arbitrary bireducible domain. -/
theorem receiver (η : CountableRank) :
    Monotone (jump η) ∧ (∀ d, d < jump η d) ∧
    ∀ (E : ER.{u}) (F : ER.{v}), deg F = jump η (deg E) → PrimeTo F E :=
  ⟨jump_mono η, strict η, fun E _ h => prime_congr (prime η E) h⟩

end
end InvariantsUniversality.PrimeChain.Jump
