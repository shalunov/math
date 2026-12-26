/-!
Shared model language for §16.4.10. This file uses only Lean's prelude.
Objects are elements of a possibly nonstandard first-order model. All sets,
functions, bijections, subsets, names and parameters are internal. The
external type of a model may be countable even when its K is uncountable.
-/
set_option autoImplicit false
set_option warningAsError true

universe u
namespace IU16410

/-- Pure first-order membership language. A quantifier pushes its variable
onto the assignment. Each formula uses only finitely many parameters. -/
inductive Formula where
  | eq (i j : Nat)
  | mem (i j : Nat)
  | bot
  | imp (p q : Formula)
  | all (p : Formula)

def push {X : Type u} (x : X) (s : Nat → X) : Nat → X
  | 0 => x
  | n+1 => s n

def Formula.holds {X : Type u} (e : X → X → Prop) (s : Nat → X) : Formula → Prop
  | .eq i j => s i = s j
  | .mem i j => e (s i) (s j)
  | .bot => False
  | .imp p q => p.holds e s → q.holds e s
  | .all p => ∀ x, p.holds e (push x s)

/-- Skolem notation for objects specified by the membership axioms below. -/
structure Sets where
  obj : Type u
  mem : obj → obj → Prop
  empty : obj
  pair : obj → obj → obj
  sUnion : obj → obj
  power : obj → obj
  app : obj → obj → obj
  omega : obj
  omegaOne : obj
  omegaTwo : obj
  K : obj

namespace Sets
variable (M : Sets.{u})
def sub (a b : M.obj) : Prop := ∀ x, M.mem x a → M.mem x b
def singleton (x : M.obj) := M.pair x x
def ordered (x y : M.obj) := M.pair (M.singleton x) (M.pair x y)
def succ (x : M.obj) := M.sUnion (M.pair x (M.singleton x))
def one := M.succ M.empty
def two := M.succ M.one
def atPair (f x y : M.obj) : Prop := M.mem (M.ordered x y) f
def inductiveSet (a : M.obj) : Prop :=
  M.mem M.empty a ∧ ∀ x, M.mem x a → M.mem (M.succ x) a
def isTrans (a : M.obj) : Prop := ∀ x, M.mem x a → M.sub x a
def Ordinal (a : M.obj) : Prop :=
  M.isTrans a ∧ (∀ x, M.mem x a → M.isTrans x) ∧
  ∀ x y, M.mem x a → M.mem y a → x = y ∨ M.mem x y ∨ M.mem y x
def Map (f a b : M.obj) : Prop :=
  (∀ t, M.mem t f → ∃ x, M.mem x a ∧ t = M.ordered x (M.app f x)) ∧
    ∀ x, M.mem x a → M.mem (M.app f x) b ∧ M.atPair f x (M.app f x)
def InjOn (f a : M.obj) : Prop :=
  ∀ x y, M.mem x a → M.mem y a → M.app f x = M.app f y → x = y
def Onto (f a b : M.obj) : Prop :=
  ∀ y, M.mem y b → ∃ x, M.mem x a ∧ M.app f x = y
def AtMost (a b : M.obj) : Prop := ∃ f, M.Map f a b ∧ M.InjOn f a
def Equinum (a b : M.obj) : Prop := ∃ f, M.Map f a b ∧ M.InjOn f a ∧ M.Onto f a b
def Card (a : M.obj) : Prop :=
  M.Ordinal a ∧ ∀ b, M.mem b a → ¬ M.Equinum b a
def InfiniteCard (a : M.obj) : Prop := M.Card a ∧ (a = M.omega ∨ M.mem M.omega a)
def Next (a b : M.obj) : Prop :=
  M.Card b ∧ M.mem a b ∧ ∀ c, M.Card c → M.mem a c → b = c ∨ M.mem b c
/-- Increasing enumeration of the infinite cardinals strictly below k. -/
def IsAleph (α k : M.obj) : Prop :=
  M.InfiniteCard k ∧ ∃ f, M.Map f α k ∧
    (∀ i j, M.mem i α → M.mem j α → (M.mem i j ↔ M.mem (M.app f i) (M.app f j))) ∧
    (∀ c, (M.mem c k ∧ M.InfiniteCard c) ↔ ∃ i, M.mem i α ∧ M.app f i = c)
def Cofinality (a k : M.obj) : Prop :=
  let cofinal := fun d => ∃ f, M.Map f d k ∧ ∀ x, M.mem x k →
    ∃ i, M.mem i d ∧ (x = M.app f i ∨ M.mem x (M.app f i))
  M.Card a ∧ cofinal a ∧ ∀ b, M.mem b a → ¬ cofinal b
def GCH : Prop := ∀ a, M.InfiniteCard a → ∃ b, M.Next a b ∧ M.Equinum (M.power a) b
def CountablePower (k : M.obj) : Prop :=
  ∃ s, (∀ f, M.mem f s ↔ M.Map f M.omega k) ∧ M.Equinum s k

/-- ZFC with definitional extensions for the operations and fixed ordinals.
Separation and replacement range over first-order formulas. Choice is
well-orderability. -/
structure ZFC : Prop where
  ext : ∀ a b, (∀ x, M.mem x a ↔ M.mem x b) → a = b
  empty_spec : ∀ x, ¬ M.mem x M.empty
  pair_spec : ∀ a b x, M.mem x (M.pair a b) ↔ x = a ∨ x = b
  union_spec : ∀ a x, M.mem x (M.sUnion a) ↔ ∃ b, M.mem b a ∧ M.mem x b
  power_spec : ∀ a x, M.mem x (M.power a) ↔ M.sub x a
  infinity : M.inductiveSet M.omega ∧ ∀ a, M.inductiveSet a → M.sub M.omega a
  foundation : ∀ a, a ≠ M.empty → ∃ b, M.mem b a ∧ ∀ x, M.mem x b → ¬ M.mem x a
  separation : ∀ (p : Formula) (s : Nat → M.obj) a,
    ∃ b, ∀ x, M.mem x b ↔ M.mem x a ∧ p.holds M.mem (push x s)
  replacement : ∀ (p : Formula) (s : Nat → M.obj) a,
    (∀ x, M.mem x a → ∃ y, p.holds M.mem (push y (push x s)) ∧
      ∀ z, p.holds M.mem (push z (push x s)) → z = y) →
    ∃ b, ∀ y, M.mem y b ↔ ∃ x, M.mem x a ∧ p.holds M.mem (push y (push x s))
  application : ∀ f x y, M.atPair f x y → (∀ z, M.atPair f x z → z = y) → M.app f x = y
  choice : ∀ a, ∃ b, M.Ordinal b ∧ M.Equinum a b
  omegaOne_spec : M.Next M.omega M.omegaOne
  omegaTwo_spec : M.Next M.omegaOne M.omegaTwo
  K_spec : M.IsAleph M.omegaOne M.K

end Sets

structure ZFCModel extends Sets.{u} where
  laws : toSets.ZFC

/-- Model-theoretic consistency, using set-sized models. -/
def ConZFC : Prop := Nonempty ZFCModel.{0}
def Consistent (P : ZFCModel.{0} → Prop) : Prop := ∃ M, P M
def Independent (P : ZFCModel.{0} → Prop) : Prop :=
  Consistent P ∧ Consistent (fun M => ¬ P M)

namespace Sets
variable (M : Sets.{u})

def bit (p i n b : M.obj) := M.atPair p (M.ordered i n) b

/-- A finite partial function K × ω ⇀ 2 in the ground universe. -/
def AddCondition (p : M.obj) : Prop :=
  (∃ n, M.mem n M.omega ∧ M.Equinum p n) ∧
  (∀ t, M.mem t p → ∃ i n b, M.mem i M.K ∧ M.mem n M.omega ∧ M.mem b M.two ∧
    t = M.ordered (M.ordered i n) b) ∧
  (∀ i n b c, M.bit p i n b → M.bit p i n c → b = c)

def Dense (D : M.obj) : Prop :=
  (∀ p, M.mem p D → M.AddCondition p) ∧
  ∀ p, M.AddCondition p → ∃ q, M.mem q D ∧ M.sub p q

/-- Valuation is computed by an internal recursion on a transitive set
containing τ. Entries without a pair of the required form are ignored. -/
def Val (G τ x : M.obj) : Prop :=
  ∃ d v r, M.isTrans d ∧ M.mem τ d ∧ M.Map v d r ∧ M.app v τ = x ∧
    ∀ σ, M.mem σ d → ∀ y, M.mem y (M.app v σ) ↔
      ∃ ρ p, M.mem ρ d ∧ M.mem p G ∧ M.atPair σ ρ p ∧ M.app v ρ = y

end Sets

/-- Transitive inclusion of the ground into its generic extension.
Every extension object has a ground name. -/
structure GenericPair where
  ground : ZFCModel.{u}
  extension : ZFCModel.{u}
  includeGround : ground.obj → extension.obj
  injective : ∀ a b, includeGround a = includeGround b → a = b
  membership : ∀ a x, extension.mem x (includeGround a) ↔
    ∃ y, ground.mem y a ∧ includeGround y = x
  generic : extension.obj
  conditions : ∀ x, extension.mem x generic →
    ∃ p, ground.AddCondition p ∧ includeGround p = x
  inhabited : ∃ p, extension.mem (includeGround p) generic
  weaker : ∀ p q, extension.mem (includeGround p) generic →
    ground.AddCondition q → ground.sub q p → extension.mem (includeGround q) generic
  directed : ∀ p q, extension.mem (includeGround p) generic →
    extension.mem (includeGround q) generic →
    ∃ r, extension.mem (includeGround r) generic ∧ ground.sub p r ∧ ground.sub q r
  meets : ∀ D, ground.Dense D → ∃ p, ground.mem p D ∧ extension.mem (includeGround p) generic
  generated : ∀ x, ∃ τ, extension.Val generic (includeGround τ) x

namespace GenericPair
variable (E : GenericPair.{u})

def readBit (i n b : E.ground.obj) : Prop :=
  ∃ p, E.extension.mem (E.includeGround p) E.generic ∧ E.ground.bit p i n b

def Antichain (d : E.ground.obj) : Prop :=
  (∀ p, E.ground.mem p d → E.ground.AddCondition p) ∧
  ∀ p q, E.ground.mem p d → E.ground.mem q d →
    (∃ r, E.ground.AddCondition r ∧ E.ground.sub p r ∧ E.ground.sub q r) → p = q

def Nice (τ : E.ground.obj) : Prop :=
  ∃ a, E.ground.Map τ E.ground.omega a ∧ ∀ n, E.ground.mem n E.ground.omega →
    E.Antichain (E.ground.app τ n) ∧ E.ground.AtMost (E.ground.app τ n) E.ground.omega

def Reads (τ : E.ground.obj) (x : E.extension.obj) : Prop :=
  ∀ n, E.ground.mem n E.ground.omega →
    (E.extension.mem (E.includeGround n) x ↔
      ∃ p, E.ground.mem p (E.ground.app τ n) ∧ E.extension.mem (E.includeGround p) E.generic)

def CCC : Prop := ∀ d, E.Antichain d → E.ground.AtMost d E.ground.omega
def Size : Prop := ∃ P, (∀ p, E.ground.mem p P ↔ E.ground.AddCondition p) ∧
  E.ground.Equinum P E.ground.K
def ColumnGraph (r : E.extension.obj) : Prop :=
  E.extension.Map r E.extension.K (E.extension.power E.extension.omega) ∧
  ∀ i, E.ground.mem i E.ground.K → ∀ n, E.ground.mem n E.ground.omega →
    (E.extension.mem (E.includeGround n) (E.extension.app r (E.includeGround i)) ↔
      E.readBit i n E.ground.one)
def Splits : Prop :=
  ∀ i j, E.ground.mem i E.ground.K → E.ground.mem j E.ground.K → i ≠ j →
    ∃ D, E.ground.Dense D ∧ ∀ p, E.ground.mem p D →
      ∃ n, E.ground.mem n E.ground.omega ∧
        E.ground.bit p i n E.ground.one ∧ E.ground.bit p j n E.ground.empty
def Roster (f : E.ground.obj) : Prop :=
  ∃ T, (∀ τ, E.ground.mem τ T ↔ E.Nice τ) ∧
    E.ground.Map f E.ground.K T ∧ E.ground.Onto f E.ground.K T

structure Preserves : Prop where
  omega : E.includeGround E.ground.omega = E.extension.omega
  omegaOne : E.includeGround E.ground.omegaOne = E.extension.omegaOne
  omegaTwo : E.includeGround E.ground.omegaTwo = E.extension.omegaTwo
  K : E.includeGround E.ground.K = E.extension.K
  card : ∀ a, E.ground.Card a ↔ E.extension.Card (E.includeGround a)
  ordinals : ∀ α, E.extension.Ordinal α →
    ∃ β, E.ground.Ordinal β ∧ E.includeGround β = α
  cof : ∀ a k, E.ground.Ordinal k → (E.ground.Cofinality a k ↔
    E.extension.Cofinality (E.includeGround a) (E.includeGround k))

end GenericPair

/-- Precise producer obligations for the forcing construction. -/
structure CohenExtension extends GenericPair.{u} where
  gch : ground.GCH
  size : toGenericPair.Size
  ccc : toGenericPair.CCC
  preserve : toGenericPair.CCC → toGenericPair.Preserves
  split : toGenericPair.Splits
  columns : ∃ r, toGenericPair.ColumnGraph r
  names : toGenericPair.CCC →
    ∀ x, extension.mem x (extension.power extension.omega) →
      ∃ τ, toGenericPair.Nice τ ∧ toGenericPair.Reads τ x
  enumerate : toGenericPair.Size → ground.CountablePower ground.K →
    ∃ f, toGenericPair.Roster f
  evaluate : ∀ f, toGenericPair.Roster f →
    ∃ d, extension.Map d extension.K (extension.power extension.omega) ∧
      ∀ i, ground.mem i ground.K →
        toGenericPair.Reads (ground.app f i) (extension.app d (includeGround i))
  sequences : ground.GCH → ground.CountablePower ground.K
  comparison : ∀ a b r d, extension.Map r a b → extension.InjOn r a →
    extension.Map d a b → extension.Onto d a b → extension.Equinum b a

namespace CohenExtension
variable (E : CohenExtension.{u})

theorem memK (x : E.extension.obj) :
    E.extension.mem x E.extension.K ↔
      ∃ i, E.ground.mem i E.ground.K ∧ E.includeGround i = x := by
  rw [← (E.preserve E.ccc).K]
  exact E.membership _ _

theorem bit_unique {i n b c : E.ground.obj}
    (hb : E.readBit i n b) (hc : E.readBit i n c) : b = c := by
  obtain ⟨p, hp, hpb⟩ := hb
  obtain ⟨q, hq, hqc⟩ := hc
  obtain ⟨r, hr, pr, qr⟩ := E.directed p q hp hq
  obtain ⟨s, hs, he⟩ := E.conditions _ hr
  have e : s = r := E.injective s r he
  subst s
  exact hs.2.2 i n b c (pr _ hpb) (qr _ hqc)

theorem column_injective {r : E.extension.obj} (hr : E.ColumnGraph r) :
    E.extension.InjOn r E.extension.K := by
  intro x y hx hy hxy
  obtain ⟨i, hi, rfl⟩ := (E.memK x).mp hx
  obtain ⟨j, hj, rfl⟩ := (E.memK y).mp hy
  apply congrArg E.includeGround
  apply Classical.byContradiction
  intro h
  obtain ⟨D, hD, sep⟩ := E.split i j hi hj h
  obtain ⟨p, hp, hg⟩ := E.meets D hD
  obtain ⟨n, hn, b, c⟩ := sep p hp
  have hm := (hr.2 i hi n hn).mpr ⟨p, hg, b⟩
  rw [hxy] at hm
  have hbit := E.bit_unique ((hr.2 j hj n hn).mp hm) ⟨p, hg, c⟩
  have hone : E.ground.mem E.ground.empty E.ground.one := by
    apply (E.ground.laws.union_spec _ _).mpr
    refine ⟨E.ground.singleton E.ground.empty, ?_, ?_⟩
    · exact (E.ground.laws.pair_spec _ _ _).mpr (.inr rfl)
    · exact (E.ground.laws.pair_spec _ _ _).mpr (.inl rfl)
  rw [hbit] at hone
  exact E.ground.laws.empty_spec _ hone

theorem reads_unique {τ : E.ground.obj} {x y : E.extension.obj}
    (hx : E.extension.mem x (E.extension.power E.extension.omega))
    (hy : E.extension.mem y (E.extension.power E.extension.omega))
    (rx : E.Reads τ x) (ry : E.Reads τ y) : x = y := by
  apply E.extension.laws.ext
  intro z
  have lift (hz : E.extension.mem z E.extension.omega) :
      ∃ n, E.ground.mem n E.ground.omega ∧ E.includeGround n = z := by
    rw [← (E.preserve E.ccc).omega] at hz
    exact (E.membership _ _).mp hz
  constructor
  · intro h
    obtain ⟨n, hn, rfl⟩ := lift ((E.extension.laws.power_spec _ _).mp hx z h)
    exact (ry n hn).mpr ((rx n hn).mp h)
  · intro h
    obtain ⟨n, hn, rfl⟩ := lift ((E.extension.laws.power_spec _ _).mp hy z h)
    exact (rx n hn).mpr ((ry n hn).mp h)

theorem onto_reals : ∃ d,
    E.extension.Map d E.extension.K (E.extension.power E.extension.omega) ∧
    E.extension.Onto d E.extension.K (E.extension.power E.extension.omega) := by
  obtain ⟨f, hf⟩ := E.enumerate E.size (E.sequences E.gch)
  obtain ⟨d, hd, rd⟩ := E.evaluate f hf
  obtain ⟨T, hT, _, sur⟩ := hf
  refine ⟨d, hd, ?_⟩
  intro x hx
  obtain ⟨τ, hτ, rx⟩ := E.names E.ccc x hx
  obtain ⟨i, hi, eq⟩ := sur τ ((hT τ).mpr hτ)
  have hi' := (E.memK (E.includeGround i)).mpr ⟨i, hi, rfl⟩
  have r := rd i hi
  rw [eq] at r
  exact ⟨E.includeGround i, hi', E.reads_unique (hd.2 _ hi').1 hx r rx⟩

end CohenExtension

theorem extension_continuum (E : CohenExtension.{u}) :
    E.extension.Equinum (E.extension.power E.extension.omega) E.extension.K := by
  obtain ⟨r, hr⟩ := E.columns
  obtain ⟨d, hd, sur⟩ := E.onto_reals
  exact E.comparison _ _ r d hr.1 (E.column_injective hr) hd sur

end IU16410

#print axioms IU16410.CohenExtension.bit_unique
#print axioms IU16410.CohenExtension.column_injective
#print axioms IU16410.CohenExtension.reads_unique
#print axioms IU16410.CohenExtension.onto_reals
#print axioms IU16410.extension_continuum
