import IU11121InternalTree
import IU11121Union

/-! Ground reduction and primitive quotient laws. The fair product,
its starting condition and the earlier segment data are universally
quantified. Existence of these data is not part of the result. -/
open Set IU16410
namespace IU11121.Forcing

def QuotientLaws {M : Sets.{0}} {P : Order M} {G : Set M.obj} (h : Generic P G) :=
  (∃ z : h.Domain, ∀ w, ¬ h.mem w z) ∧
  (∀ u v : h.Domain, ∃ z, ∀ a, h.mem a z ↔ a = u ∨ a = v) ∧
  (∀ z : h.Domain, ∃ a, ∀ w, h.mem w a ↔ ∃ u, h.mem u z ∧ h.mem w u)

def ProductConclusion (A : ZFCModel.{0}) (k j x b ν p : A.obj)
    (fair : FairProduct A.toSets k j x b ν) : Prop :=
  let R := randomOrder A.laws fair.2.2.2.1
  ∃ G, p ∈ G ∧ GroundFilter A.toSets b ν G ∧
    ∃ h : Generic R G, QuotientLaws h ∧
      (∀ s φ, Formula.holds h.mem (h.name ∘ s) φ ↔ Seen G (Forces R s φ)) ∧
      (∀ u t, A.mem u b → Diff A.toSets x u t → (t ∈ G ↔ u ∉ G)) ∧
      (∀ u v a, A.mem u b → A.mem v b → Intersection A.toSets u v a →
        (a ∈ G ↔ u ∈ G ∧ v ∈ G)) ∧
      (∀ f a, A.Map f A.omega b → Inc A.toSets f → UnionSeq A.toSets f a →
        (a ∈ G ↔ ∃ n, A.mem n A.omega ∧ A.app f n ∈ G)) ∧
      (∃ bits : (i : A.obj) → A.mem i j → A.obj,
        (∀ i hi, A.mem (bits i hi) A.two ∧ ∃ D ∈ G, BitEvent A.toSets x i (bits i hi) D) ∧
        ∀ u a e, FiniteSubset A.toSets u j → A.Map a u A.two →
          Cylinder A.toSets x u a e → e ∈ G →
          ∀ i (hi : A.mem i j), A.mem i u → bits i hi = A.app a i)

theorem product_consequences (A : ZFCModel.{0}) [Countable A.obj]
    {k j x b ν p : A.obj} (fair : FairProduct A.toSets k j x b ν)
    (start : Positive A.toSets b ν p) : ProductConclusion A k j x b ν p fair := by
  obtain ⟨G,hp,hg,h,sat⟩ := product_truth A.laws fair start
  have pr := fair.2.2.2.1
  exact ⟨G,hp,hg,h,⟨empty_quotient A.laws h,pairing_quotient A.laws h,
    union_quotient A.laws pr h⟩,sat,fun _ _ => filter_complement A.laws pr h,
    fun _ _ _ => filter_cap A.laws pr h,fun _ _ => filter_limit A.laws pr h,
    array A.laws fair h⟩

/-- Arbitrary internal products, including k = A.omegaTwo, together
with the semantic construction for the limit at that same ordinal.
This does not identify the two forcings or their quotients. -/
theorem ground_reduction (con : ConZFC) :
    ∃ A : ZFCModel.{0}, Countable A.obj ∧
      (∀ k j x b ν p (fair : FairProduct A.toSets k j x b ν),
        Positive A.toSets b ν p → ProductConclusion A k j x b ν p fair) ∧
      (∀ (st : A.obj → Stage A.toSets) p, Condition st A.omegaTwo p →
        ∃ G, p ∈ G ∧ ∃ h : Generic (segment st A.omegaTwo A.laws) G,
          (∀ s φ, Formula.holds h.mem (h.name ∘ s) φ ↔
            Seen G (Forces (segment st A.omegaTwo A.laws) s φ)) ∧
          ∀ d, (∀ q, Condition st A.omegaTwo q →
            ∃ r, A.mem r d ∧ Condition st A.omegaTwo r ∧ Extension st A.omegaTwo r q) →
              ∃ t ∈ G, A.mem t d) := by
  obtain ⟨A,h⟩ := Hull.countable_model con
  exact ⟨A,h,fun _ _ _ _ _ _ fair => product_consequences A fair,
    fun st _ => segment_semantics st A.omegaTwo A.laws⟩

#print axioms ground_reduction
end IU11121.Forcing
