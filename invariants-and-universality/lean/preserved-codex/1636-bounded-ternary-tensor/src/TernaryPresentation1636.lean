import TernaryMap1636

/-! The two inputs are countable disjoint unions of signed support
charts. The output is the Borel domain of canonical stream codes. -/
noncomputable section
namespace IU.Model1636.Hosts.Ternary.Chart
open Steps IU1632 IU1633 IU1633.Names RealCount IU1645 TG EastonBV
open Binary.Chart (Args BP BR Page Sheet domain first_eq named_test)
open Binary (Two duo)
open scoped Classical
variable {A U : Type} [CompleteBooleanAlgebra A] {r : V → RealName A} (hr : Bijection r)

structure Atlas (r : V → RealName A) : Prop where
  count : Countable Sheet3
  borel : ∀ {U : Type} {s : Sheet} (x : Args A U → Page A s), BP x → Borel (fun w => domain (x w))
  onto : ∀ p : A, ⊥ < p → ∀ z : Point A, ∃ b : A, ⊥ < b ∧ b ≤ p ∧
    ∃ s : Sheet, ∃ c : Coef s, ∃ x : Page A s, Represents r b c x z
  total : ∀ p : A, ∀ s : Sheet, ∀ c : Coef s, ∀ x : Page A s, p ≤ domain x → ∃ z, Represents r p c x z
  index : ∀ p : A, ⊥ < p → ∀ s t : Sheet, ∀ c : Coef s, ∀ d : Coef t, ∀ x : Page A s, ∀ y : Page A t,
    ∀ z, Represents r p c x z → Represents r p d y z → s = t
  signs : ∀ p : A, ⊥ < p → ∀ s : Sheet, ∀ c d : Coef s, ∀ x y : Page A s, ∀ z,
    Represents r p c x z → Represents r p d y z → c = d
  unique : ∀ p : A, ∀ s : Sheet, ∀ c : Coef s, ∀ x y : Page A s, ∀ z, Represents r p c x z →
    Represents r p c y z → ∀ i d, Agree p (x i d) (y i d)
  single : ∀ p : A, ∀ s : Sheet, ∀ c : Coef s, ∀ x : Page A s, ∀ z w, Represents r p c x z →
    Represents r p c x w → p ≤ z.agree w
  stable : ∀ p : A, ∀ s : Sheet, ∀ c : Coef s, ∀ x : Page A s, ∀ z w, Represents r p c x z →
    p ≤ w.agree z → Represents r p c x w
  source : ∀ p : A, ∀ s : Sheet, ∀ c : Coef s, ∀ x y : Page A s, ∀ z, Represents r p c x z →
    (∀ i d, Agree p (x i d) (y i d)) → Represents r p c y z

include hr in
theorem atlas : Atlas r := by
  refine ⟨countable,fun _ h => h.domain_test,fun _ hn z => cover hr z hn,
    fun _ _ c _ hd => realize hr c hd,fun _ hn _ _ _ _ _ _ _ h g => h.sheet hr g hn,
    fun _ hn _ _ _ _ _ _ h g => h.coefficients hr g hn,
    fun _ _ _ _ _ _ h g => h.unique hr g,fun _ _ _ _ _ _ h g => h.functional hr g,
    fun _ _ _ _ _ _ h g => h.move g,?_⟩
  intro p s c x y z h e
  refine ⟨le_iInf fun i => (first_eq (x := x) (y := y) (Equiv.refl s) e i i.val p le_rfl).mp
    (le_iInf_iff.mp h.1 i),fun b bp a ha => h.2 b bp a ?_⟩
  exact fun i d => agree_trans (restrictAgree (e i d) bp) (ha i d)

structure Presentation (r : V → RealName A) (H : Two A) : Prop where
  named : ∀ {U : Type} {T : IU1633.Test A U}, Borel T →
    ∃ D : Name A, EastonBV.Name.sub D (space A U) = ⊤ ∧ test D = T
  charts : Atlas r
  reals : Bijection r
  inputFull : ∀ i z, (H.input i).carrier z = ⊤
  inputZero : ∀ i, ∀ c : Coef ∅, ∀ x : Page A (∅ : Sheet), Represents r ⊤ c x (H.input i).unit
  inputInv : ∀ i p, ∀ s : Sheet, ∀ c : Coef s, ∀ x : Page A s, ∀ z, Represents r p c x z →
    Represents r p (opposite c) x ((H.input i).inv z)
  count : ∀ s t : Sheet, Countable (Pick s t)
  inputBorel : ∀ {U : Type} {s t : Sheet} (κ : Coef s) (σ : Coef t)
    (x : Args A U → Page A s) (y : Args A U → Page A t), BP x → BP y → ∀ g : Pick s t,
    Borel (fun w => piece κ σ (x w) (y w) g) ∧ BP (fun w => sub (x w) (y w) g)
  inputTotal : ∀ p : A, ∀ s t : Sheet, ∀ κ : Coef s, ∀ σ : Coef t,
    ∀ x : Page A s, ∀ y : Page A t, ∀ z w, Represents r p κ x z → Represents r p σ y w →
      p ≤ ⨆ g, piece κ σ x y g
  inputAdd : ∀ i, ∀ p : A, ∀ s t : Sheet, ∀ κ : Coef s, ∀ σ : Coef t,
    ∀ x : Page A s, ∀ y : Page A t, ∀ z w, Represents r p κ x z → Represents r p σ y w →
    ∀ g, p ≤ piece κ σ x y g → Represents r p g.2.1 (sub x y g) ((H.input i).mul z w)
  outputDomain : ∀ p z, H.output.has p z ↔ p ≤ valid (realOfColor r z)
  outputBorel : ∀ {U : Type} (a : Args A U → RealName A), BR a → Borel (fun t => valid (a t))
  outputEq : ∀ p : A, ∀ z w : Point A,
    p ≤ z.agree w ↔ Agree p (realOfColor r z) (realOfColor r w)
  outputOnto : ∀ p a, p ≤ valid a → ∃ z, H.output.has p z ∧ Agree p a (realOfColor r z)
  outputZero : realOfColor r H.output.unit = bits 0
  outputInv : ∀ z, realOfColor r (H.output.inv z) = bits (readY r z + readY r z)
  outputAdd : ∀ z w, realOfColor r (H.output.mul z w) = bits (readY r z + readY r w)
  outputSum : ∀ {U : Type} (a b : Args A U → RealName A), BR a → BR b →
    BR (fun t => bits (asY (a t) + asY (b t)))
  operation : ∀ s t : Sheet, ∀ κ : Coef s, ∀ σ : Coef t,
    ∃ f : Page A s → Page A t → RealName A,
    (∀ {U : Type} (x : Args A U → Page A s) (y : Args A U → Page A t),
      BP x → BP y → BR (fun w => f (x w) (y w))) ∧
    ∀ p : A, ∀ x : Page A s, ∀ y : Page A t, ∀ z w, Represents r p κ x z → Represents r p σ y w →
      Agree p (realOfColor r (H.op (duo z w))) (f x y)

theorem presentation (F : Operation A (Fin 2)) : Presentation r (host F hr) where
  named := named_test
  charts := atlas hr
  reals := hr
  inputFull _ _ := rfl
  inputZero _ := empty_rep
  inputInv _ _ _ _ _ _ := inv_rep
  count _ _ := count_pick
  inputBorel κ σ _ _ := borel_add κ σ
  inputTotal _ _ _ _ _ _ _ _ _ := pieces_cover hr
  inputAdd _ _ _ _ _ _ _ _ _ _ := piece_correct hr
  outputDomain := valid_point hr
  outputBorel _ := valid_borel
  outputEq _ _ _ := ⟨paste_congr r,paste_reflect hr⟩
  outputOnto := valid_surj hr
  outputZero := write_real hr _
  outputInv _ := write_real hr _
  outputAdd _ _ := write_real hr _
  outputSum _ _ h g := ((borel_read h).add (borel_read g)).codes
  operation _ _ κ σ := ⟨fun x y => bits (tensor F κ σ x y),
    fun _ _ h g => (borel_tensor F κ σ h g).codes,fun _ _ _ _ _ => tensor_real F hr⟩

end IU.Model1636.Hosts.Ternary.Chart
