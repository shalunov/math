import OrdinaryReflection1794

/-! Choose the very axes from the preserved all-name result. All arities
work in one ordinary extension of one ground. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I P : Type u} [CompleteBooleanAlgebra B] [Preorder P] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}


def Arity (e : Presentation P B) (H : FilterOn M P) (κ θ : Cardinal.{u}) (n : ℕ) :=
  ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I) (X : I → Type u), Fintype.card I = n ∧
    Full.OnAxes B κ θ X ∧ Reflection e H X κ ∧ (∃ G : Generic M B, Domains G κ X) ∧
    Exact (extension H) θ (view e H X κ)

theorem arities (e : Presentation P B) (hk : ℵ₀ ≤ κ) (ht : IU1631.Result B κ)
    (hb : ℵ₀ ≤ θ) (all : Full.AllNames B κ θ) :
    ∀ᶠ M in club, ∀ H : FilterOn M P, ∀ G : Generic M B, ∀ m : Interpretation G κ θ,
      Link e H m → G.holds (Full.continuum B κ) → ∀ n : ℕ, 2 ≤ n → Arity e H κ θ n := by
  have h : ∀ᶠ M in club, ∀ n : ULift.{u} ℕ, 2 ≤ n.down →
      ∀ H : FilterOn M P, ∀ G : Generic M B, ∀ m : Interpretation G κ θ,
        Link e H m → Size G (Cantor B) κ → Arity e H κ θ n.down := by
    apply each
    intro n
    by_cases hn : 2 ≤ n.down
    · obtain ⟨I,hi,hnt,X,he,hx⟩ := all.2.2 _ hn
      filter_upwards [reflection X κ θ e,interpreted hk ht hb all.1 hx.ground,
        any_axes (B := B) κ θ X] with M r i a _ H G m l hr
      obtain ⟨d,h⟩ := a G m (i G hr).number
      exact ⟨I,hi,hnt,X,he,hx,r H G m l d,⟨G,d⟩,l.exact d h⟩
    · exact Eventually.of_forall fun _ hn' => (hn hn').elim
  have ct := Full.continuumT (B := B) κ
  unfold Truth at ct
  filter_upwards [h,ct] with M ha hc H G m l hr n hn
  exact ha ⟨n⟩ hn H G m l ((hc G).mp hr)

structure Result (e : Presentation P B) (H : FilterOn M P) (κ θ : Cardinal.{u}) : Prop where
  sizes : Sizes H κ θ (eval e H (Cantor B)) (eval e H (Power.name B κ))
  arities : ∀ n : ℕ, 2 ≤ n → Arity e H κ θ n

def Continuum (e : Presentation P B) (H : FilterOn M P) (κ : Cardinal.{u}) :=
  SetBijection (extension H) (segment M κ) (eval e H (Cantor B))

structure Evaluation (e : Presentation P B) (H : FilterOn M P) (κ θ : Cardinal.{u}) : Prop where
  ground : GroundGeneric H
  groundSubset : base M ⊆ extension H
  transitive : ∀ a ∈ extension H, ∀ b ∈ a, b ∈ extension H
  cardinalObjects : ∀ q ∈ ({ℵ₀,κ,θ,2 ^ κ} : Set Cardinal.{u}), segment M q ∈ base M
  reflects : Hit e H (Full.continuum B κ) ↔ Continuum e H κ
  witness : ∃ G : Generic M B, ∃ m : Interpretation G κ θ, Link e H m
  range : ∀ z, z ∈ extension H ↔ ∃ a : Name B, Own M a ∧ z.Equiv (eval e H a)
  pairName : ∀ a : Name B, Own M a → old M (encode e a) ∈ base M ∧
    Hereditary M P (old M (encode e a)) ∧ (val H (old M (encode e a))).Equiv (eval e H a)
  reverse : ∀ a : PSet.{u}, Own M a → (eval e H (readName e a)).Equiv (val H (old M a))
  eq : ∀ a : Name B, Own M a → ∀ b : Name B, Own M b →
    ((eval e H a).Equiv (eval e H b) ↔ Hit e H (beq a b))
  mem : ∀ a : Name B, Own M a → ∀ b : Name B, Own M b →
    (eval e H a ∈ eval e H b ↔ Hit e H (Name.mem a b))
  pair : ∀ a : Name B, Own M a → ∀ b : Name B, Own M b →
    (eval e H (Name.pair a b)).Equiv (pairSet (eval e H a) (eval e H b))
  product : ∀ a : Name B, Own M a → ∀ b : Name B, Own M b → ∀ z : SetObj.{u},
    z ∈ eval e H (Internal.product a b) ↔
      ∃ x ∈ eval e H a, ∃ y ∈ eval e H b, z.Equiv (pairSet x y)
  functions : ∀ a : Name B, Own M a → ∀ b : Name B, Own M b →
    FullFunctions (extension H) (eval e H a) (eval e H b) (eval e H (space a b))
  subsets : ∀ a : Name B, Own M a →
    FullSubsets (extension H) (eval e H a) (eval e H (powers a))

theorem evaluate_all (e : Presentation P B) (κ θ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ H : FilterOn M P, ∀ G : Generic M B, ∀ m : Interpretation G κ θ,
      Projects e H G → Faithful e H → Link e H m ∧ Evaluation e H κ θ := by
  filter_upwards [closed (B := B),coding e,reading e,generic e κ θ,Full.continuum_iff (B := B) κ θ,
    own (ordPreset (ℵ₀ : Cardinal.{u}).ord),own (ordPreset κ.ord),own (ordPreset θ.ord),
    own (ordPreset (2 ^ κ : Cardinal.{u}).ord)] with M cl d r g h o k t q H G m p f
  have c : Chart e H m := ⟨cl,p⟩
  have l : Link e H m := ⟨c,d,r,f,g H G m c f⟩
  refine ⟨l,l.ground,c.base_in d,fun _ ha _ hb => l.down ha hb,?_,
    (p _).symm.trans ((h G m).trans l.continuum_iff.symm),⟨G,m,l⟩,c.range d r f,
    fun a ha => ⟨(base_mem _).mpr ⟨_,d.listed _ ha,.refl _⟩,c.hereditary d ha,c.val_encode d ha⟩,
    fun _ ha => c.eval_read d r f ha,fun _ ha _ hb => c.eq ha hb,fun _ ha _ hb => c.mem ha hb,
    fun _ ha _ hb => c.pair ha hb,fun _ ha _ hb => l.product_mem ha hb,
    fun _ ha _ hb => l.funSpace ha hb,fun _ ha => l.subsets ha⟩
  intro a ha
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact (base_mem _).mpr ⟨_,o,.refl _⟩
  · exact (base_mem _).mpr ⟨_,k,.refl _⟩
  · exact (base_mem _).mpr ⟨_,t,.refl _⟩
  · exact (base_mem _).mpr ⟨_,q,.refl _⟩

end IU1794.Extension.Internal.Ordinary
end
