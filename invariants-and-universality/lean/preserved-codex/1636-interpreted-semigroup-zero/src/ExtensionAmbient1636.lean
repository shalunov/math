import ExtensionTrace1636

/-! A concrete obstruction to using a measurable space on external
points to interpret all internal Borel predicates in both directions.
No assumption on the size of the external space is needed. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name EastonGround IU1632 Steps
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

theorem preimage_set (D F B : Obj U) :
    ∃ S : Obj U, ∀ x, x ∈ S ↔ x ∈ D ∧ ∃ y, Edge F x y ∧ y ∈ B := by
  obtain ⟨f,rfl⟩ := onto U F
  obtain ⟨b,rfl⟩ := onto U B
  refine separate U (f := fun x => ⨆ y, mem (pair x y) f ⊓ mem y b)
    (Stable.any fun _ => (stable_edge' _ _).and (Stable.const _)) D fun x => ?_
  exact ex_iff U ((stable_edge f x).and (Stable.inside b))
    fun y => by rw [edge_obj,mem_obj,both]

theorem numeral_mem (n : ℕ) : numeral U n ∈ omega U :=
  U.up (finite_list.entry n) U.top

universe v
theorem outside_trace (h : ∃ y ∈ omega U, ∀ n, y ≠ numeral U n)
    {X : Type v} [MeasurableSpace X] [MeasurableSingletonClass X]
    (φ : {x // x ∈ reals U} → X) (hin : Function.Injective φ) :
    ∃ T : Set X, T.Countable ∧ MeasurableSet T ∧
      ¬ ∃ B : Obj U, ∀ a : {x // x ∈ reals U}, φ a ∈ T ↔ a.val ∈ B := by
  obtain ⟨F,f,fi⟩ := point_map U
  choose y hy he using fun n => f.value (numeral_mem U n)
  let r (n : ℕ) := φ ⟨y n,hy n⟩
  refine ⟨Set.range r,Set.countable_range r,(Set.countable_range r).measurableSet,?_⟩
  rintro ⟨B,e⟩
  obtain ⟨S,s⟩ := preimage_set U (omega U) F B
  refine cut_not_set U h ⟨S,fun x => ?_⟩
  rw [s]
  constructor
  · rintro ⟨hx,z,hz,hb⟩
    obtain ⟨n,hn⟩ := (e ⟨z,(f.bounds hz).2⟩).mpr hb
    have eq := congrArg Subtype.val (hin hn)
    change y n = z at eq
    exact ⟨n,fi _ hx _ (numeral_mem U n) _ hz (eq ▸ he n)⟩
  · rintro ⟨n,rfl⟩
    exact ⟨numeral_mem U n,_,he n,(e ⟨y n,hy n⟩).mp ⟨n,rfl⟩⟩

theorem product_outside_trace {P : Type} [Preorder P] (F : Table P) (e : Roster)
    (V : Ultra (PosetRO (Pair F e)))
    {X : Type v} [MeasurableSpace X] [MeasurableSingletonClass X]
    (φ : {x // x ∈ reals V} → X) (hin : Function.Injective φ) :
    ∃ T : Set X, T.Countable ∧ MeasurableSet T ∧
      ¬ ∃ B : Obj V, ∀ a : {x // x ∈ reals V}, φ a ∈ T ↔ a.val ∈ B := by
  obtain ⟨w,hw⟩ := Integral.nonstandard F e V
  exact outside_trace V (missing_numeral V w (fun n => by
    rw [← IU1645.Test.atom_at];exact hw n)) φ hin
end IU.Model1636.Extension
