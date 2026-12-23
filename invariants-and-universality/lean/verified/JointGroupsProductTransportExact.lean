module
public import JointGroupsPrimeUpperExact
public import JointGroupsPrimeLowerExact
public import JointGroupsNaturalTailExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root
noncomputable section

instance bitTableOrder {b : Cardinal.{u}} : Preorder (BitTable b) where
  le := TableReceives
  le_refl A := ⟨Function.Embedding.refl _,Function.Embedding.refl _,fun _ _ => rfl⟩
  le_trans A B C := by
    rintro ⟨f,g,h⟩ ⟨f',g',h'⟩
    exact ⟨f.trans f',g.trans g',fun x y => (h' (f x) (g y)).trans (h x y)⟩

instance primeFamilyOrder {b : Cardinal.{u}} {p : ℕ} : Preorder (PrimeTensorCode b p) where
  le G H := G.val.receives H.val
  le_refl G := by
    let : Group G.val.verts := G.val.group
    exact ⟨MonoidHom.id _,fun _ _ h => h⟩
  le_trans G H K := by
    let : Group G.val.verts := G.val.group
    let : Group H.val.verts := H.val.group
    let : Group K.val.verts := K.val.group
    rintro ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨g.comp f,hg.comp hf⟩

def GraphProductCover {I : Type u} (J : ExceptionIdeal I) (a b : I → Cardinal.{u}) (q : Cardinal.{u}) : Prop :=
  JointCover J (fun i (G : GraphCode (a i)) (H : GraphCode (b i)) => Nonempty (G.graph ↪g H.graph)) q

def PrimeGroupProductCover {I : Type u} (J : ExceptionIdeal I) (p : ℕ)
    (a b : I → Cardinal.{u}) (q : Cardinal.{u}) : Prop :=
  JointCover J (fun i (G : PrimeTensorCode (a i) p) (H : PrimeTensorCode (b i) p) => G.val.receives H.val) q

theorem prime_group_table_cover_iff {I : Type u} (J : ExceptionIdeal I) {p : ℕ} (hp : p.Prime) (ho : Odd p)
    {a b : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (hb : ∀ i, ℵ₀ ≤ b i) (hab : ∀ i, a i ≤ b i) (q : Cardinal.{u}) :
    TableCover J (fun _ => ULift.{u} Bool) a b q ↔ PrimeGroupProductCover J p a b q := by
  choose ask hAsk using fun i (G : PrimeTensorCode (a i) p) =>
    prime_guest_receiving_table (ha i) (hb i) (hab i) hp ho G
  constructor
  · exact joint_cover_of_coding J ask (fun i H => primeTableReceiver (hb i) hp ho H) hAsk q
  · exact joint_cover_of_coding J (fun i T => primeRequestCode hp T ho (ha i))
      (fun _ H => readPrimeHost H.val) (fun i T H => table_received_from_primeRequest hp ho (ha i) T H.val) q

/-- The three actual product orders in uni:cap:product-transport. At each
bound there are graph, rectangular table, and odd-prime class-two group
codings that preserve every good coordinate, hence also arbitrary ideals. -/
theorem product_transport_exact {I : Type u} [Nonempty I] {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (b : I → Cardinal.{u}) (hb : ∀ i, ℵ₀ ≤ b i) :
    (Order.cof (Tuple b) = Order.cof (∀ i, BitTable (b i)) ∧
      Order.cof (∀ i, BitTable (b i)) = Order.cof (∀ i, PrimeTensorCode (b i) p)) ∧
    ∀ J : ExceptionIdeal I,
      sInf {q | GraphProductCover J b b q} = sInf {q | TableCover J (fun _ => ULift.{u} Bool) b b q} ∧
      sInf {q | TableCover J (fun _ => ULift.{u} Bool) b b q} = sInf {q | PrimeGroupProductCover J p b b q} := by
  have hB J (q : Cardinal.{u}) :
      TableCover J (fun _ => ULift.{u} Bool) b b q ↔ GraphProductCover J b b q :=
    binary_graph_joint_equiv J hb hb q
  have hP J (q : Cardinal.{u}) :
      TableCover J (fun _ => ULift.{u} Bool) b b q ↔ PrimeGroupProductCover J p b b q :=
    prime_group_table_cover_iff J hp ho hb hb (fun _ => le_rfl) q
  have h₁ (q : Cardinal.{u}) : Order.cof (∀ i, BitTable (b i)) ≤ q ↔ Order.cof (Tuple b) ≤ q :=
    (orderCof_le_iff_cofinalAt q).trans ((emptyJoint_cover_iff _ q).symm.trans
      ((hB emptyExceptions q).trans ((emptyJoint_cover_iff _ q).trans (orderCof_le_iff_cofinalAt q).symm)))
  have h₂ (q : Cardinal.{u}) : Order.cof (∀ i, BitTable (b i)) ≤ q ↔
      Order.cof (∀ i, PrimeTensorCode (b i) p) ≤ q :=
    (orderCof_le_iff_cofinalAt q).trans ((emptyJoint_cover_iff _ q).symm.trans
      ((hP emptyExceptions q).trans ((emptyJoint_cover_iff _ q).trans (orderCof_le_iff_cofinalAt q).symm)))
  exact ⟨⟨le_antisymm ((h₁ _).mp le_rfl) ((h₁ _).mpr le_rfl),
    le_antisymm ((h₂ _).mpr le_rfl) ((h₂ _).mp le_rfl)⟩,fun J =>
      ⟨congrArg sInf (Set.ext fun q => (hB J q).symm),congrArg sInf (Set.ext fun q => hP J q)⟩⟩


def RawIdealCover {I : Type u} (F : Set (Set I)) {A : I → Type u}
    (R : ∀ i, A i → A i → Prop) (q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (x y : ∀ i, A i) => {i | ¬ R i (x i) (y i)} ∈ F) q

theorem improperIdeal_budget {I : Type u} (F : Set (Set I))
    (hdown : ∀ {s t}, s ⊆ t → t ∈ F → s ∈ F) (hU : Set.univ ∈ F)
    {A : I → Type u} (a : ∀ i, A i) (R : ∀ i, A i → A i → Prop) (q : Cardinal.{u}) :
    RawIdealCover F R q ↔ 1 ≤ q := by
  constructor
  · rintro ⟨S,hS,h⟩
    obtain ⟨x,hx,_⟩ := h a
    exact (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨x,hx⟩⟩)).trans hS
  · intro h
    exact ⟨{a},(Cardinal.mk_singleton a).trans_le h,fun _ =>
      ⟨a,Set.mem_singleton _,hdown (Set.subset_univ _) hU⟩⟩

/-- Also includes the degenerate possibility of an improper ideal. -/
theorem product_transport_ideal_literal {I : Type u} [Nonempty I]
    {p : ℕ} (hp : p.Prime) (ho : Odd p) (b : I → Cardinal.{u}) (hb : ∀ i, ℵ₀ ≤ b i)
    (F : Set (Set I)) (hempty : ∅ ∈ F)
    (hdown : ∀ {s t}, s ⊆ t → t ∈ F → s ∈ F)
    (hunion : ∀ {s t}, s ∈ F → t ∈ F → s ∪ t ∈ F) :
    let G := RawIdealCover F (fun i (x y : GraphCode (b i)) => x ≤ y)
    let B := RawIdealCover F (fun i (x y : BitTable (b i)) => x ≤ y)
    let P := RawIdealCover F (fun i (x y : PrimeTensorCode (b i) p) => x ≤ y)
    sInf {q | G q} = sInf {q | B q} ∧ sInf {q | B q} = sInf {q | P q} := by
  dsimp only
  by_cases hU : Set.univ ∈ F
  · let g (i : I) : GraphCode (b i) := ⟨∅,⊥⟩
    let t (i : I) : BitTable (b i) := ⟨∅,∅,fun x _ => x.property.elim⟩
    let a (i : I) : PrimeTensorCode (b i) p := primeRequestCode hp (t i) ho (hb i)
    have hG q := improperIdeal_budget F @hdown hU g (fun _ x y => x ≤ y) q
    have hT q := improperIdeal_budget F @hdown hU t (fun _ x y => x ≤ y) q
    have hA q := improperIdeal_budget F @hdown hU a (fun _ x y => x ≤ y) q
    exact ⟨congrArg sInf (Set.ext fun q => (hG q).trans (hT q).symm),
      congrArg sInf (Set.ext fun q => (hT q).trans (hA q).symm)⟩
  · exact (product_transport_exact hp ho b hb).2 ⟨F,hempty,@hdown,@hunion,hU⟩

#print axioms product_transport_ideal_literal

#print axioms product_transport_exact
end
end IU.Root.Ch17.JointGroups
