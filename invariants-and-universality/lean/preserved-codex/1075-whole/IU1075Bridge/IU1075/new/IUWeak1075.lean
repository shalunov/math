import IUCone1075

/-! Weak universality for arbitrary countable Borel sources, with physical tapes. -/
namespace IU1075
open MeasureTheory MulAction Set Function
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

variable {X Y G Q : Type}

def walk (e : ℕ → Y → Y) : ℕ → Y → Y
  | 0 => id
  | n+1 => walk e n.unpair.2 ∘ e n.unpair.1
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le _)

def encode (e : ℕ → Y → Y) (c : Y → Cantor) (x : Y) : Cantor :=
  fun n => c (walk e n.unpair.1 x) n.unpair.2

theorem read_edge (e : ℕ → Y → Y) (c : Y → Cantor) (x : Y) (i : ℕ) :
    physicalTapeReducesTo (encode e c (e i x)) (encode e c x) := by
  let O : Set (ℕ →. ℕ) := {physicalTapeOracle (encode e c x)}
  have hor : ActualTotalRecursiveIn O (fun j => (encode e c x j).toNat) :=
    Nat.RecursiveIn.oracle _ rfl
  change ActualTotalRecursiveIn O (fun j => (encode e c (e i x) j).toNat)
  open ActualTotalRecursiveIn in
    have h := comp hor (pair (comp succ (pair (const i) left)) right)
    convert h using 1
  funext n
  simp only [Function.comp_apply, encode, Nat.unpair_pair, walk]

theorem into_turing [MeasurableSpace Y] [StandardBorelSpace Y]
    (E : Y → Y → Prop) (he : Equivalence E)
    (me : MeasurableSet {p : Y × Y | E p.1 p.2}) (ce : ∀ y, {z | E y z}.Countable) :
    ∃ f : Y → Cantor, Measurable f ∧ Injective f ∧
      ∀ y z, E y z → actualTapeDegreeSame (f y) (f z) := by
  obtain ⟨D,_,⟨d⟩⟩ := cantor_presentation_1073 Y
  let c : Y → Cantor := fun y => (d y).val
  have mc : Measurable c := measurable_subtype_coe.comp d.measurable
  obtain ⟨e,m,h⟩ := LusinNovikov.exists_total_borel_enumerator me ce
    (fun y => ⟨y, he.refl y⟩)
  have mw (n : ℕ) : Measurable (walk e n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => rw [walk]; exact measurable_id
      | succ n =>
        rw [walk]
        exact (ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le n))).comp (m _)
  refine ⟨encode e c, measurable_pi_iff.mpr (fun n =>
      (measurable_pi_apply n.unpair.2).comp (mc.comp (mw n.unpair.1))), ?_, ?_⟩
  · intro x y hxy
    apply d.injective
    apply Subtype.ext
    funext i
    simpa [encode,walk,c] using congrFun hxy (Nat.pair 0 i)
  · intro x y hxy
    obtain ⟨i,hi⟩ := (h x y).mp hxy
    obtain ⟨j,hj⟩ := (h y x).mp (he.symm hxy)
    exact ⟨hj ▸ read_edge e c y j,hi ▸ read_edge e c x i⟩

variable [Group G] [Group Q]

def WeakActionUniversal (G : Type) [Group G] : Prop :=
  ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
    (_ : MulAction G X) (_ : MeasurableConstSMul G X),
    ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (E : Y → Y → Prop),
      Equivalence E → MeasurableSet {p : Y × Y | E p.1 p.2} →
      (∀ y, {z | E y z}.Countable) →
      ∃ f : Y → X, Measurable f ∧ (∀ x, {y | f y = x}.Countable) ∧
        ∀ y z, E y z → f y ∈ orbit G (f z)

theorem weak_of_cone [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] [MeasurableConstSMul G X] {f : Cantor → X} (mf : Measurable f)
    (hom : ∀ x y, actualTapeDegreeSame x y → f x ∈ orbit G (f y))
    (thin : ThinOnCone f) : WeakActionUniversal G := by
  obtain ⟨b,hb⟩ := thin
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro Y _ _ E he me ce
  obtain ⟨w,mw,iw,hw⟩ := into_turing E he me ce
  let u := physicalInterleaveTape b ∘ w
  have iu : Injective u := (actualFixedSection_injective false b).comp iw
  have mu : Measurable u := (actualFixedSection_measurable false b).comp mw
  refine ⟨f ∘ u, mf.comp mu, fun x => ((hb x).preimage iu).mono ?_, ?_⟩
  · exact fun y hy => ⟨physicalInterleaveTape_left_reduces b (w y),hy⟩
  · intro y z hyz
    obtain ⟨h,k⟩ := hw y z hyz
    exact hom _ _ ⟨physicalInterleaveTape_least (physicalInterleaveTape_left_reduces b (w z))
      (physicalTapeReducesTo_trans h (physicalInterleaveTape_right_reduces b (w z))),
      physicalInterleaveTape_least (physicalInterleaveTape_left_reduces b (w y))
      (physicalTapeReducesTo_trans k (physicalInterleaveTape_right_reduces b (w y)))⟩

theorem inflate (π : G →* Q) (onto : Surjective π) (h : WeakActionUniversal Q) :
    WeakActionUniversal G := by
  obtain ⟨X,mX,sX,act,mact,univ⟩ := h
  let _ : MulAction G X := MulAction.compHom X π
  have m : MeasurableConstSMul G X := ⟨fun g => mact.measurable_const_smul (π g)⟩
  refine ⟨X,mX,sX,inferInstance,m,?_⟩
  intro Y _ _ E he me ce
  obtain ⟨f,mf,cf,hf⟩ := univ Y E he me ce
  refine ⟨f,mf,cf,fun y z hyz => ?_⟩
  obtain ⟨q,hq⟩ := mem_orbit_iff.mp (hf y z hyz)
  obtain ⟨g,rfl⟩ := onto q
  exact mem_orbit_iff.mpr ⟨g,hq⟩

theorem weak_iff_of_forward [Countable G] [Countable Q] (π : G →* Q) (onto : Surjective π)
    (forward : ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
      [MulAction G X] [MeasurableConstSMul G X] (f : Cantor → X), Measurable f →
      (∀ x y, actualTapeDegreeSame x y → f x ∈ orbit G (f y)) →
      ThinOnCone f → ThinOnCone (fun x => (stabilizer G (f x)).map π)) :
    WeakActionUniversal G ↔ WeakActionUniversal Q := by
  refine ⟨?_, inflate π onto⟩
  rintro ⟨X,mX,sX,act,mact,univ⟩
  obtain ⟨f,mf,cf,hf⟩ := univ Cantor actualTapeDegreeSame actualTapeDegreeSame_equivalence
    actualTapeDegreeSame_borel actualTapeDegreeSame_countable
  have thin : ThinOnCone f := ⟨fun _ => false,fun y => (cf y).mono fun _ h => h.2⟩
  exact weak_of_cone ((projected_borel π).comp mf) (projected_hom π hf)
    (forward X f mf hf thin)

end IU1075
