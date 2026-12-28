import WeftTransfer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll
variable {O : IU11121.Forcing.Order V.toSets} {M : Presentation O}
variable {φ : Formula}

/-- Names in any one internal set are handled by a single table before
forcing. After the change to a dense presentation, both arguments are
evaluated in the full quotient using the actual restricted filter. -/
theorem dense_table [Countable V.obj] (o : OrderOn V P L) (d : DenseOn V P L X)
    (M : Presentation (internalOrder o))
    (N : Presentation (internalOrder (restricted_order o d)))
    (f : SilverLanguage.Formula (Fin 2)) (A : V.obj) :
    ∃ B F, V.Map F A B ∧
    ∀ {G : Set V.obj}, ∀ g : Generic (internalOrder o) G,
      let h := (dense_segment o d g).1
      let E := extension M g
      let j := checkInclusion M g
      ∃ i : Inclusion (extension N h) E, Function.Surjective i.j ∧
        let val := fun t => interpret E (i.j (filterObj N h)) (j.j t)
        (∀ y : E.obj, ∃ t, val t = y) ∧
        ∀ x, V.mem x A → ((∃ y, silverAt E f (val x) y) ↔ silverAt E f (val x) (val (V.app F x))) := by
  obtain ⟨B,F,a,b⟩ := uniform_names N f A
  refine ⟨B,F,a,?_⟩
  intro G g h E j
  obtain ⟨i,t,_,k,_⟩ := same_extension o d M g N h
  refine ⟨i,t,?_⟩
  intro val
  have eq (x) : val x = i.j (h.name x) := (k x).symm
  constructor
  · intro y
    obtain ⟨u,rfl⟩ := t y
    obtain ⟨v,rfl⟩ := as_name h u
    exact ⟨v,eq v⟩
  intro x m
  rw [eq,eq]
  refine ⟨?_,fun l => ⟨_,l⟩⟩
  rintro ⟨y,l⟩
  obtain ⟨u,rfl⟩ := t y
  exact (silver_at_onto i t f _ _).mp (((b x m).2 h).mp ⟨u,(silver_at_onto i t f _ _).mpr l⟩)

theorem silver_ground (f : SilverLanguage.Formula (Fin 2))
    (u : ∃ δ, IU13B1.Large.Woodin V δ) (h : silverHolds V (silverEvery f)) :
    let H := Cross.hull V
    silverHolds H (silverEvery f) ∧
    (∃ δ, IU13B1.Large.Woodin H δ ∧ WithWoodin H δ) ∧
    ∀ A, ∃ B F, H.Map F A B ∧ ∀ x, H.mem x A →
      resolver H (silverReversed f) (pres H).carrier (pres H).edges x (H.app F x) := by
  intro H
  have : Countable H.obj := Cross.small_hull V
  exact ⟨(silver_hull V _).mpr h,prepared_woodin u,resolver_graph (pres H) f⟩

end IU13B2.Dyadic.InternalTree.Loom
