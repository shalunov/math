import CountMixed
import IU331ScottPalette

/-! Canonical-Equivalences.tex 380–420 and 442–455, ordinary ZFC reading. -/
namespace InvariantsUniversality.CountArity.Dock.Bind
open Set Function InvariantsUniversality.HomogeneousHost
open scoped Classical
noncomputable section

section Lower
universe u
variable {J : Type} {I : Type u} [LinearOrder J] [LinearOrder I]
    [WellFoundedLT I] (σ : J ≃o I)

theorem recursion (i : J) (F : Scott.Diagram) (u : Scott.Word) (F' : Scott.Diagram)
    (v : Scott.Word) : Scott.Approx (σ i) F u F' v =
      (Scott.Atomic F u F' v ∧ ∀ j : Iio i,
        (∀ a, ∃ d, Scott.Approx (σ j.val) F (a::u) F' (d::v)) ∧
        (∀ d, ∃ a, Scott.Approx (σ j.val) F (a::u) F' (d::v))) := by
  rw [Scott.approx_eq]
  apply propext
  refine and_congr_right fun _ => ⟨fun h j => h ⟨σ j.val,σ.lt_iff_lt.mpr j.property⟩,?_⟩
  intro h k
  obtain ⟨j,e⟩ := σ.surjective k.val
  have hj : j < i := σ.lt_iff_lt.mp (e.symm ▸ k.property)
  have r := h ⟨j,hj⟩
  simp only [e] at r
  exact r

omit [WellFoundedLT I] in
theorem first_equiv {A : Type} (R : I → A → A → Prop) (a b : A) :
    hostFirstComparable (fun j => R (σ j)) a b ↔ hostFirstComparable R a b := by
  constructor
  · rintro ⟨j,p,d,x⟩
    refine ⟨σ j,?_,d,x⟩
    intro k hk
    obtain ⟨l,rfl⟩ := σ.surjective k
    exact p l (σ.lt_iff_lt.mp hk)
  · rintro ⟨k,p,d,x⟩
    obtain ⟨j,rfl⟩ := σ.surjective k
    exact ⟨j,fun l lt => p _ (σ.lt_iff_lt.mpr lt),d,x⟩

end Lower

variable {B : Type} [MeasurableSpace B] [StandardBorelSpace B]
  (E : Setoid B) (borel : MeasurableSet {p : B × B | E.r p.1 p.2})
  (classifiable : Scott.Classifiable E)

include borel classifiable in
theorem fixed_graph :
    let q := Quotient.mk E
    ∃ (R : Quotient E → Quotient E → Prop) (M : B → Scott.Diagram)
      (κ : Set Ordinal.{0}) (_ : Countable κ) (_ : WellFoundedLT (WithTop κ)),
      ScottPalette.Classifies (I := WithTop κ) E M ∧
      (∀ z : Fin 2 → B, ScottPalette.Distinct E z →
        (R (q (z 0)) (q (z 1)) ↔
          ScottPalette.Comparable (ScottPalette.reader (I := WithTop κ) M z) 0 1)) ∧
      Measurable (fun b : ℕ → B => color R (range (q ∘ b))) ∧
      ∀ g, Reduction q g → FullOn (color R) (range (q ∘ g)) ∧
        ∃ f, Reduction q f ∧ range (q ∘ f) ⊆ range (q ∘ g) ∧
          (∀ a b, R (q (f a)) (q (f b)) ↔ Comp (read a.val) (read b.val)) ∧
          Measurable (fun r m => f (Join.listing r m)) ∧
          ∀ r, let S := range (q ∘ f ∘ Join.listing r)
               S ⊆ range (q ∘ f) ∧ S.Countable ∧ S.Infinite ∧ color R S = r := by
  obtain ⟨M,m,_,κ,ct,wf,c,_⟩ := ScottPalette.fixed E borel classifiable
  let I := WithTop (↥κ)
  let σ : Shrink.{0} I ≃o I := (orderIsoShrink.{0} I).symm
  let : Countable (Shrink.{0} I) := σ.injective.countable
  have cl (a b : B) : E.r a b ↔
      ∀ j, hostLayerAgreement (Scott.leLayer M) (σ j) a b := by
    rw [c]
    exact ⟨fun h j => h (σ j),fun h i => by obtain ⟨j,rfl⟩ := σ.surjective i; exact h j⟩
  obtain ⟨N,H,reader,tests,_,pair,go⟩ := Ranked.connect E M
    Scott.test (fun j => Scott.Approx (σ j)) (Scott.test_borel m) (recursion σ) cl
  obtain ⟨p,thin⟩ := go mixed
  refine ⟨H.edge,M,κ,ct,wf,c,?_,Join.countable H wellFounded_lt reader tests thin p⟩
  intro z hz
  exact ((pair (z 0) (z 1)).trans (first_equiv σ (Scott.leLayer M) (z 0) (z 1))).trans
    (ScottPalette.reader_pair c hz (show (0 : Fin 2) ≠ 1 by decide)).symm

abbrev Unordered (Y : Type) := {s : Set Y // s.Countable ∧ s.Infinite}
def domain (q : B → Quotient E) := {a : ℕ → B | (range (q ∘ a)).Infinite}

def represented (q : B → Quotient E) (a : domain E q) : Unordered (Quotient E) :=
  ⟨range (q ∘ a.val),countable_range _,a.property⟩

include borel in
omit [StandardBorelSpace B] in
theorem domain_borel : MeasurableSet (domain E (Quotient.mk E)) := by
  have eq : MeasurableSet {p : B × B | Quotient.mk E p.1 = Quotient.mk E p.2} :=
    borel.congr (Set.ext fun _ => ⟨fun h => @Quotient.sound _ E _ _ h,Quotient.exact⟩)
  apply (listed_infinite eq MeasurableSet.univ).congr
  have same (a : ℕ → B) : listed (Quotient.mk E) univ a = range (Quotient.mk E ∘ a) := by
    ext z
    simp only [listed,mem_ofPred_eq,mem_univ,true_and,mem_range,comp_apply]
  ext a
  exact iff_of_eq (congrArg Set.Infinite (same a))

include borel classifiable in
/-- One unordered coloring, Borel on its full enumeration domain. A single
representative family inside each original reduction realizes every real. -/
theorem countable_arity_ZFC :
    let q := Quotient.mk E
    MeasurableSet (domain E q) ∧
    ∃ C : Unordered (Quotient E) → Cantor,
      Measurable (fun a : domain E q => C (represented E q a)) ∧
      (∀ a b : domain E q, range (q ∘ a.val) = range (q ∘ b.val) →
        C (represented E q a) = C (represented E q b)) ∧
      (∀ g, Reduction q g → ∀ r, ∃ S : Unordered (Quotient E),
        S.val ⊆ range (q ∘ g) ∧ C S = r) ∧
      ∀ g, Reduction q g → ∃ a : Cantor → domain E q, Measurable a ∧
        ∀ r, (represented E q (a r)).val ⊆ range (q ∘ g) ∧ C (represented E q (a r)) = r := by
  obtain ⟨R,_,_,_,_,_,_,m,all⟩ := fixed_graph E borel classifiable
  refine ⟨domain_borel E borel,fun S => color R S.val,m.comp measurable_subtype_coe,
    fun _ _ h => congrArg (color R) h,?_,?_⟩
  · intro g hg r
    obtain ⟨S,sub,ct,inf,e⟩ := (all g hg).1 r
    exact ⟨⟨S,ct,inf⟩,sub,e⟩
  · intro g hg
    obtain ⟨f,_,sub,_,mf,a⟩ := (all g hg).2
    exact ⟨fun r => ⟨fun n => f (Join.listing r n),(a r).2.2.1⟩,mf.subtype_mk,
      fun r => ⟨(a r).1.trans sub,(a r).2.2.2⟩⟩

end
end InvariantsUniversality.CountArity.Dock.Bind
