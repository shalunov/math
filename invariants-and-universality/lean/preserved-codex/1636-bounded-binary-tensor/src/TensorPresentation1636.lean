import TensorAddition1636

/-! Actual standard Borel charts for the constructed named tensor.
Each input sort is a countable disjoint union of Borel subsets of
finite powers of Cantor space. The output is Cantor space. The laws
below specify local bijections and the structure maps in the charts. -/
noncomputable section
namespace IU.Model1636.Hosts.Binary.Chart
open Steps IU1632 IU1633 IU1633.Names RealCount IU1645 TG EastonBV EastonBV.Name
open scoped Classical
variable {A U : Type} [CompleteBooleanAlgebra A] {p q : A}
  {r : V → RealName A} (hr : Bijection r)

theorem named_test {T : IU1633.Test A U} (ht : Borel T) :
    ∃ D : Name A, EastonBV.Name.sub D (space A U) = ⊤ ∧ test D = T := by
  apply (test_iff T).mp
  intro b x y h
  induction ht with
  | const => rfl
  | coord i n => exact h i n
  | neg _ ih =>
    have e := (Same.of_inf ih).neg
    exact le_antisymm (le_inf inf_le_left ((e _ inf_le_left).mp inf_le_right))
      (le_inf inf_le_left ((e _ inf_le_left).mpr inf_le_right))
  | union _ _ ih =>
    rw [inf_iSup_eq,inf_iSup_eq]
    exact iSup_congr ih

structure Atlas (r : V → RealName A) : Prop where
  count : Countable Sheet
  borel : ∀ {U : Type} {s : Sheet} (x : Args A U → Page A s), BP x → Borel (fun w => domain (x w))
  onto : ∀ p : A, ⊥ < p → ∀ z : Point A, ∃ b : A, ⊥ < b ∧ b ≤ p ∧
    ∃ s : Sheet, ∃ x : Page A s, Represents r b x z
  total : ∀ p : A, ∀ s : Sheet, ∀ x : Page A s, p ≤ domain x → ∃ z, Represents r p x z
  index : ∀ p : A, ⊥ < p → ∀ s t : Sheet, ∀ x : Page A s, ∀ y : Page A t, ∀ z,
    Represents r p x z → Represents r p y z → s = t
  unique : ∀ p : A, ∀ s : Sheet, ∀ x y : Page A s, ∀ z, Represents r p x z →
    Represents r p y z → ∀ i d, Agree p (x i d) (y i d)
  single : ∀ p : A, ∀ s : Sheet, ∀ x : Page A s, ∀ z w, Represents r p x z →
    Represents r p x w → p ≤ z.agree w
  stable : ∀ p : A, ∀ s : Sheet, ∀ x : Page A s, ∀ z w, Represents r p x z →
    p ≤ w.agree z → Represents r p x w
  source : ∀ p : A, ∀ s : Sheet, ∀ x y : Page A s, ∀ z, Represents r p x z →
    (∀ i d, Agree p (x i d) (y i d)) → Represents r p y z

include hr in
theorem atlas : Atlas r := by
  refine ⟨inferInstance,fun _ h => h.domain_test,fun _ hn z => cover hr z hn,
    fun _ _ _ hd => realize hr hd,fun _ hn _ _ _ _ _ h g => h.sheet hr g hn,
    fun _ _ _ _ _ h g => h.unique hr g,fun _ _ _ _ _ h g => h.functional hr g,
    fun _ _ _ _ _ h g => h.move g,?_⟩
  intro p s x y z h e
  refine ⟨le_iInf fun i => (first_eq (x := x) (y := y) (Equiv.refl s) e i i.val p le_rfl).mp
    (le_iInf_iff.mp h.1 i),fun b bp a ha => h.2 b bp a ?_⟩
  exact fun i d => agree_trans (restrictAgree (e i d) bp) (ha i d)

structure Presentation (r : V → RealName A) (H : Two A) : Prop where
  named : ∀ {U : Type} {T : IU1633.Test A U}, Borel T →
    ∃ D : Name A, EastonBV.Name.sub D (space A U) = ⊤ ∧ test D = T
  charts : Atlas r
  reals : Bijection r
  inputFull : ∀ i z, (H.input i).carrier z = ⊤
  inputZero : ∀ i, ∀ x : Page A (∅ : Sheet), Represents r ⊤ x (H.input i).unit
  inputInv : ∀ i z, (H.input i).inv z = z
  count : ∀ s t : Sheet, Countable (Pick s t)
  inputBorel : ∀ {U : Type} {s t : Sheet} (x : Args A U → Page A s) (y : Args A U → Page A t),
    BP x → BP y → ∀ g : Pick s t,
      Borel (fun w => piece (x w) (y w) g) ∧ BP (fun w => Chart.sub (x w) (y w) g)
  inputTotal : ∀ p : A, ∀ s t : Sheet, ∀ x : Page A s, ∀ y : Page A t, ∀ z w,
    Represents r p x z → Represents r p y w → p ≤ ⨆ g, piece x y g
  inputAdd : ∀ i, ∀ p : A, ∀ s t : Sheet, ∀ x : Page A s, ∀ y : Page A t, ∀ z w,
    Represents r p x z → Represents r p y w → ∀ g, p ≤ piece x y g →
      Represents r p (Chart.sub x y g) ((H.input i).mul z w)
  outputFull : ∀ z, H.output.carrier z = ⊤
  outputEq : ∀ p : A, ∀ z w : Point A,
    p ≤ z.agree w ↔ Agree p (bits (readY r z)) (bits (readY r w))
  outputOnto : ∀ y : RealName A, ∃ z, bits (readY r z) = y
  outputZero : readY r H.output.unit = 0
  outputInv : ∀ z, H.output.inv z = z
  outputAdd : ∀ z w, readY r (H.output.mul z w) = readY r z + readY r w
  outputBorel : ∀ {U : Type} (a b : Args A U → RealName A), BR a → BR b →
    BY (fun t => asY (a t) + asY (b t))
  operation : ∀ s t : Sheet, ∃ f : Page A s → Page A t → Y A,
    (∀ {U : Type} (x : Args A U → Page A s) (y : Args A U → Page A t),
      BP x → BP y → BY (fun w => f (x w) (y w))) ∧
    ∀ p : A, ∀ x : Page A s, ∀ y : Page A t, ∀ z w, Represents r p x z → Represents r p y w →
      Agree p (bits (readY r (H.op (duo z w)))) (bits (f x y))

theorem presentation (F : Operation A (Fin 2)) : Presentation r (host F hr) where
  named := named_test
  charts := atlas hr
  reals := hr
  inputFull _ _ := rfl
  inputZero _ := empty_rep
  inputInv _ := inv_rep
  count _ _ := count_pick
  inputBorel _ _ := borel_add
  inputTotal _ _ _ _ _ _ _ := pieces_cover hr
  inputAdd _ _ _ _ _ _ _ _ := piece_correct hr
  outputFull _ := rfl
  outputEq _ _ _ := (matchY hr _ _ _).trans (masked _ _ _)
  outputOnto y := ⟨_,out_real hr y⟩
  outputZero := out_zero hr
  outputInv := inverse_read hr
  outputAdd := out_mul hr
  outputBorel _ _ := borel_output
  operation _ _ := ⟨tensor F, fun _ _ => borel_tensor F, fun _ _ _ _ _ => tensor_read F hr⟩

end IU.Model1636.Hosts.Binary.Chart
