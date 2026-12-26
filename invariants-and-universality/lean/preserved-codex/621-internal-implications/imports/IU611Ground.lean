import CohenModel

/-! First-order semantics for §6.1. All quantifiers over sets, ordinals,
strategies, plays and codes range over the same membership structure.
In particular, internal well-foundedness tests internal subsets only. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u
variable (M : Sets.{u})

/-- ZF in the pure membership language. The last two clauses specify how
the neutral language reads function application and the object ω₁.
Neither K nor the constant for ω₂ is used. -/
class ZF : Prop where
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
  omegaOne_spec : ∀ a, M.mem a M.omegaOne ↔ M.Ordinal a ∧ M.AtMost a M.omega

def GraphOn (f a : M.obj) : Prop :=
  (∀ t, M.mem t f → ∃ x, M.mem x a ∧ t = M.ordered x (M.app f x)) ∧
  ∀ x, M.mem x a → M.atPair f x (M.app f x)

def Square (r a : M.obj) : Prop :=
  ∀ t, M.mem t r → ∃ x y, M.mem x a ∧ M.mem y a ∧ t = M.ordered x y

def WellOrder (r a : M.obj) : Prop :=
  Square M r a ∧
  (∀ x, M.mem x a → ¬ M.atPair r x x) ∧
  (∀ x y z, M.mem x a → M.mem y a → M.mem z a →
    M.atPair r x y → M.atPair r y z → M.atPair r x z) ∧
  (∀ x y, M.mem x a → M.mem y a → x = y ∨ M.atPair r x y ∨ M.atPair r y x) ∧
  ∀ b, M.sub b a → b ≠ M.empty →
    ∃ x, M.mem x b ∧ ∀ y, M.mem y b → ¬ M.atPair r y x

def TC (a t : M.obj) : Prop :=
  M.mem a t ∧ M.isTrans t ∧ ∀ b, M.mem a b → M.isTrans b → M.sub t b

def HC (a : M.obj) : Prop := ∃ t, TC M a t ∧ M.AtMost t M.omega

def SubHC (s : M.obj) : Prop := ∀ a, M.mem a s → HC M a

def Simultaneous (s : M.obj) : Prop :=
  ∃ f, GraphOn M f s ∧ ∀ a, M.mem a s → ∃ t, TC M a t ∧ WellOrder M (M.app f a) t

def IsW (w : M.obj) : Prop :=
  ∀ a, M.mem a w ↔ M.sub a M.omegaOne ∧ M.AtMost a M.omega

def Cantor (c : M.obj) : Prop := ∀ x, M.mem x c ↔ M.Map x M.omega M.two

def E0 (x y : M.obj) : Prop :=
  ∃ n, M.mem n M.omega ∧ ∀ i, M.mem i M.omega → ¬ M.mem i n → M.app x i = M.app y i

def Orbit (c x a : M.obj) : Prop := ∀ y, M.mem y a ↔ M.mem y c ∧ E0 M x y

def Quotient (c q : M.obj) : Prop :=
  ∀ a, M.mem a q ↔ ∃ x, M.mem x c ∧ Orbit M c x a

def Baire (x : M.obj) : Prop := M.Map x M.omega M.omega

def Word (d s : M.obj) : Prop := ∃ n, M.mem n M.omega ∧ M.Map s n d

def Through (d n x y : M.obj) : Prop :=
  ∀ i, M.mem i n → M.mem (M.app x i) d ∧ M.app x i = M.app y i

/-- Turn 0 is I. Alternation is witnessed on n+1, so no standardness
assumption on the model's natural numbers enters the definition. -/
def Turn (n b : M.obj) : Prop :=
  ∃ g, M.Map g (M.succ n) M.two ∧ M.app g M.empty = M.empty ∧
    (∀ i, M.mem i n → M.app g i ≠ M.app g (M.succ i)) ∧ M.app g n = b

def Positions (d b a : M.obj) : Prop :=
  ∀ s, M.mem s a ↔ ∃ n, M.mem n M.omega ∧ Turn M n b ∧ M.Map s n d

def Follows (d b f x : M.obj) : Prop :=
  ∀ n, M.mem n M.omega → Turn M n b →
    ∀ s, M.Map s n d → M.sub s x → M.app x n = M.app f s

def Wins (d b : M.obj) (P : M.obj → Prop) : Prop :=
  ∃ a f, Positions M d b a ∧ M.Map f a d ∧
    ∀ x, M.Map x M.omega d → Follows M d b f x → P x

def Determined (d : M.obj) (P : M.obj → Prop) : Prop :=
  Wins M d M.empty P ∨ Wins M d M.one (fun x => ¬ P x)

/-- Gale–Stewart on ω, with a play coded by its two columns. A strategy is
its response graph on full opponent streams. I's output through move n
depends on the first n opponent moves. II can also see the move at n. -/
def Space (B : M.obj) : Prop := ∀ x, M.mem x B ↔ Baire M x

def Causal (B f : M.obj) (first : Bool) : Prop :=
  ∀ n, M.mem n M.omega → ∀ x y, M.mem x B → M.mem y B →
    (∀ i, M.mem i (if first then n else M.succ n) → M.app x i = M.app y i) →
      M.app (M.app f x) n = M.app (M.app f y) n

def AD : Prop := ∀ B, Space M B → ∀ a, Square M a B →
  (∃ f, M.Map f B B ∧ Causal M B f true ∧ ∀ y, M.mem y B → M.atPair a (M.app f y) y) ∨
  (∃ g, M.Map g B B ∧ Causal M B g false ∧ ∀ x, M.mem x B → ¬ M.atPair a x (M.app g x))

def DCR : Prop := ∀ a r, (∀ x, M.mem x a → Baire M x) → Square M r a →
  (∀ x, M.mem x a → ∃ y, M.mem y a ∧ M.atPair r x y) →
  ∀ x, M.mem x a → ∃ f, M.Map f M.omega a ∧ M.app f M.empty = x ∧
    ∀ n, M.mem n M.omega → M.atPair r (M.app f n) (M.app f (M.succ n))

def IsTheta (c θ : M.obj) : Prop :=
  M.Ordinal θ ∧ θ ≠ M.empty ∧
  (¬ ∃ f, M.Map f c θ ∧ M.Onto f c θ) ∧
  ∀ d, M.mem d θ → d ≠ M.empty → ∃ f, M.Map f c d ∧ M.Onto f c d

def ContinuousReadout (d f : M.obj) : Prop :=
  ∀ x, M.Map x M.omega d → ∀ n, M.mem n M.omega →
    ∃ k, M.mem k M.omega ∧ ∀ y, M.Map y M.omega d → Through M d k x y →
      Through M M.omega n (M.app f x) (M.app f y)

def OrdinalAD : Prop :=
  ∃ c θ, Cantor M c ∧ IsTheta M c θ ∧
    ∀ d, M.mem d θ → ∀ p, (∀ x, M.mem x p ↔ M.Map x M.omega d) →
      ∀ f, GraphOn M f p → (∀ x, M.mem x p → Baire M (M.app f x)) →
        ContinuousReadout M d f → ∀ a, (∀ y, M.mem y a → Baire M y) →
          Determined M d (fun x => M.mem (M.app f x) a)

def Child (d s t : M.obj) : Prop :=
  M.sub s t ∧ ∃ n, M.mem n M.omega ∧ M.Map s n d ∧ M.Map t (M.succ n) d

/-- Internal well-founded tree on an ordinal. Leaf labels are basic open
cylinders. Unary nodes in neg are complements. Other nodes are unions
over their immediate successors, with the empty union allowed. -/
def SyntaxTree (d tree leaf labels neg : M.obj) : Prop :=
  M.Ordinal d ∧ M.mem M.empty tree ∧
  (∀ t, M.mem t tree → Word M d t) ∧
  (∀ t, M.mem t tree → ∀ s, Word M d s → M.sub s t → M.mem s tree) ∧
  (∀ a, M.sub a tree → a ≠ M.empty →
    ∃ s, M.mem s a ∧ ∀ t, M.mem t a → ¬ Child M d s t) ∧
  M.sub leaf tree ∧ M.sub neg tree ∧ GraphOn M labels leaf ∧
  (∀ s, M.mem s leaf → Word M M.omega (M.app labels s) ∧
    ∀ t, M.mem t tree → ¬ Child M d s t) ∧
  ∀ s, M.mem s neg → ¬ M.mem s leaf ∧ ∃ t, M.mem t tree ∧ Child M d s t ∧
    ∀ u, M.mem u tree → Child M d s u → u = t

def Evaluation (d tree leaf labels neg x v : M.obj) : Prop :=
  M.sub v tree ∧ ∀ s, M.mem s tree → (M.mem s v ↔
    (M.mem s leaf ∧ M.sub (M.app labels s) x) ∨
    (M.mem s neg ∧ ∃ t, M.mem t tree ∧ Child M d s t ∧ ¬ M.mem t v) ∨
    (¬ M.mem s leaf ∧ ¬ M.mem s neg ∧ ∃ t, M.mem t tree ∧ Child M d s t ∧ M.mem t v))

def InfinityBorel (a : M.obj) : Prop :=
  ∃ d tree leaf labels neg, SyntaxTree M d tree leaf labels neg ∧
    ∀ x, Baire M x → ∃ v, Evaluation M d tree leaf labels neg x v ∧
      (M.mem M.empty v ↔ M.mem x a)

structure ADPlus : Prop where
  ad : AD M
  dc : DCR M
  ordinal : OrdinalAD M
  borel : ∀ a, (∀ x, M.mem x a → Baire M x) → InfinityBorel M a

/-- The claim to prove. The model is required to supply the sets.
No map into the reals or uniform countable enumeration occurs. -/
def QHC : Prop := ∃ c q w, Cantor M c ∧ Quotient M c q ∧ IsW M w ∧
  SubHC M w ∧ ¬ M.AtMost q w ∧ Simultaneous M w ∧ M.AtMost w w ∧
  ∀ s, SubHC M s →
    ((¬ M.AtMost q s) ↔ Simultaneous M s) ∧ (Simultaneous M s ↔ M.AtMost s w)

end IU611
