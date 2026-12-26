import IU1082Client
import TauMeagre

/-!
# §10.8.3. The classical null ideal is model-dependent

The posets have literal word and word-pair presentations. A model in the
conclusion is an actual valuation extension of a specified transitive set.
-/
noncomputable section
namespace IU1083

open IU1082 IUActualGroundForcing ZFSet MeasureTheory PiNat
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical

abbrev Z := ZFSet.{0}
abbrev Word := List Bool

def tag (s : Word) : Z := nat (Encodable.encode s)
theorem tag_inj : Function.Injective tag :=
  fun _ _ e => Encodable.encode_injective (nat_injective e)

def words : Z := ZFSet.range tag
theorem tag_mem (s : Word) : tag s ∈ words := mem_range.mpr ⟨s,rfl⟩
abbrev W := ↥words
def node (s : Word) : W := ⟨tag s,tag_mem s⟩
theorem nodes : Function.Surjective node := by
  rintro ⟨x,hx⟩
  obtain ⟨s,rfl⟩ := mem_range.mp hx
  exact ⟨s,rfl⟩

def order : Z := pairSep (fun a b => ∃ s t : Word, tag s = a ∧ tag t = b ∧ t <+: s)
  words words

theorem order_iff {s t : Word} : pair (tag s) (tag t) ∈ order ↔ t <+: s := by
  rw [order,mem_pairSep]
  constructor
  · rintro ⟨_,_,_,_,e,u,v,rfl,rfl,h⟩
    obtain ⟨e₁,e₂⟩ := pair_inj.mp e
    rwa [tag_inj e₁,tag_inj e₂]
  · exact fun h => ⟨_,tag_mem s,_,tag_mem t,rfl,s,t,rfl,rfl,h⟩

structure Base (M : Z) : Prop where
  trans : M.IsTransitive
  model : ModelsGround M
  count : Countable (↥M)
  nodes_in : words ∈ M
  order_in : order ∈ M

variable {M N : Z}

def Base.P (B : Base M) : InternalForcing M where
  carrier := words
  orderCode := order
  down := fun hy hx => B.trans.mem_trans hx hy
  carrier_mem := B.nodes_in
  order_mem := B.order_in
  order_sub := by
    intro z h
    obtain ⟨_,ha,_,hb,rfl,_⟩ := mem_pairSep.mp h
    exact pair_mem_prod.mpr ⟨ha,hb⟩
  refl := by
    intro p
    obtain ⟨s,rfl⟩ := nodes p
    exact order_iff.mpr (List.prefix_refl s)
  trans := by
    intro p q r
    obtain ⟨s,rfl⟩ := nodes p
    obtain ⟨t,rfl⟩ := nodes q
    obtain ⟨u,rfl⟩ := nodes r
    exact fun h k => order_iff.mpr ((order_iff.mp k).trans (order_iff.mp h))

def branch (x : Cantor) : Set W := {p | ∃ s : Word, p = node s ∧ x ∈ wordCylinder s}

theorem branch_iff {x : Cantor} {s : Word} : node s ∈ branch x ↔ x ∈ wordCylinder s := by
  constructor
  · rintro ⟨t,e,h⟩
    rwa [tag_inj (congrArg Subtype.val e)]
  · exact fun h => ⟨s,rfl,h⟩

def Base.ext (B : Base M) (x : Cantor) : Z := extension B.P (branch x)

def Cohen (M : Z) (x : Cantor) : Prop :=
  ∀ D ∈ M, D ⊆ words → (∀ s : Word, ∃ t : Word, s <+: t ∧ tag t ∈ D) →
    ∃ t : Word, x ∈ wordCylinder t ∧ tag t ∈ D

def Adjoins (M : Z) (x : Cantor) (N : Z) : Prop :=
  ∃ B : Base M, Cohen M x ∧ Generic B.P (branch x) ∧ N = B.ext x ∧ real x ∈ N

/-- A partial surjection, with arguments coded in the second coordinate. -/
structure Covers (a b f : Z) : Prop where
  onto : ∀ x ∈ a, ∃ y ∈ b, pair x y ∈ f
  single : ∀ x ∈ a, ∀ z ∈ a, ∀ y ∈ b, pair x y ∈ f → pair z y ∈ f → x = z

def CardinalIn (M a : Z) : Prop := a ∈ M ∧ a.IsOrdinal ∧
  ∀ b ∈ a, ¬ ∃ f ∈ M, Covers a b f

def SameStructure (M N : Z) : Prop :=
  (∀ a : Z, a.IsOrdinal → (a ∈ M ↔ a ∈ N)) ∧
  (∀ a : Z, CardinalIn M a ↔ CardinalIn N a)

/-- First-order formulas with n free places. Equality is definable by
extensionality and is also included as an atomic predicate. -/
inductive Form : ℕ → Type where
  | mem {n} (i j : Fin n) : Form n
  | eq {n} (i j : Fin n) : Form n
  | conj {n} (a b : Form n) : Form n
  | neg {n} (a : Form n) : Form n
  | ex {n} (a : Form (n+1)) : Form n

def sat (M : Z) {n : ℕ} : Form n → (Fin n → Z) → Prop
  | .mem i j, e => e i ∈ e j
  | .eq i j, e => e i = e j
  | .conj a b, e => sat M a e ∧ sat M b e
  | .neg a, e => ¬sat M a e
  | .ex a, e => ∃ x ∈ M, sat M a (Fin.cons x e)

/-- Semantic ZFC for transitive sets. Extensionality and foundation are
inherited. Choice is the ordinal enumeration principle. Collection and
separation together yield replacement, for every membership formula. -/
structure FullZFC (M : Z) : Prop where
  trans : M.IsTransitive
  infinity : ZFSet.omega ∈ M
  pairing : ∀ x ∈ M, ∀ y ∈ M, ({x,y} : Z) ∈ M
  union : ∀ x ∈ M, sUnion x ∈ M
  power : ∀ x ∈ M, ∃ y ∈ M, ∀ z ∈ M, z ∈ y ↔ z ⊆ x
  choice : ∀ x ∈ M, ∃ a ∈ M, a.IsOrdinal ∧ ∃ f ∈ M, Covers x a f
  sep : ∀ {n} (φ : Form (n+1)) (e : Fin n → Z), (∀ i, e i ∈ M) →
    ∀ x ∈ M, ZFSet.sep (fun z => sat M φ (Fin.cons z e)) x ∈ M
  collect : ∀ {n} (φ : Form (n+2)) (e : Fin n → Z), (∀ i, e i ∈ M) →
    ∀ x ∈ M, ∃ y ∈ M, ∀ z ∈ x,
      (∃ w ∈ M, sat M φ (Fin.cons w (Fin.cons z e))) →
      ∃ w ∈ y, sat M φ (Fin.cons w (Fin.cons z e))

def BorelReduction (A : RandomStage N) (B : RandomStage M) (f : R N → R M) : Prop :=
  Measurable f ∧ ∀ x y : R N, A.E x y ↔ B.E (f x) (f y)

def Obstruction (A : RandomStage N) (B : RandomStage M) : Prop :=
  (¬ ∃ f, Weak A B f) ∧ (¬ ∃ f, BorelReduction A B f)

def OrdinaryNull (M : Z) : Prop :=
  (∀ c : Code, c.raw ∈ M → (c.raw ∉ RandomRaw.carrier M ↔ fairHaar c.denote = 0)) ∧
  (∀ x : Cantor, x ∈ R M ↔ ∀ c : Code, c.raw ∈ M → fairHaar c.denote = 0 → x ∉ c.denote)

def Common (M N L : Z) (c d : Cantor) : Prop :=
  ∃ z : Cantor, ∃ U : Z, Adjoins M z U ∧ Adjoins N d U ∧ Adjoins L c U

/-- The whole corollary with a continuous injection witnessing the continuum.
Each pair has the same extension even as a single Cohen extension of M. -/
def Printed (H : CTM M) : Prop :=
  OrdinaryNull M ∧
  (∃ c N, ∃ K : CTM N, Adjoins M c N ∧ SameStructure M N ∧ OrdinaryNull N ∧
    Obstruction K.random H.random) ∧
  ∃ (C : Cantor → Cantor) (X : Cantor → Z) (K : ∀ i, CTM (X i)),
    Continuous C ∧ Function.Injective C ∧ Function.Injective X ∧
    (∀ i, Adjoins M (C i) (X i) ∧ SameStructure M (X i) ∧ OrdinaryNull (X i) ∧
      (FullZFC M → FullZFC (X i))) ∧
    ∀ i j, i ≠ j → Obstruction (K i).random (K j).random ∧
      Obstruction (K j).random (K i).random ∧ Common M (X i) (X j) (C i) (C j)

end IU1083
