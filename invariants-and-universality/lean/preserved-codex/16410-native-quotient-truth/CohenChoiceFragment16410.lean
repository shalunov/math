import CohenQuotientCarrier16410
import CohenQuotientFoundation16410
import CohenQuotientReplacement16410

/-! The exact weak fragment needed to form functional graphs and
collapse suborders. In particular there is no choice or well-ordering
field in this interface. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000

namespace IU16410.CohenRealization.Weak
open IU11121.Forcing
variable {M : Sets.{0}}

structure Fragment (M : Sets.{0}) : Prop extends ValOperations M where
  empty_spec : ∀ x, ¬ M.mem x M.empty
  union_spec : ∀ a x, M.mem x (M.sUnion a) ↔ ∃ b, M.mem b a ∧ M.mem x b
  foundation : ∀ a, a ≠ M.empty → ∃ b, M.mem b a ∧ ∀ x, M.mem x b → ¬ M.mem x a
  separation : ∀ (p : Formula) (s : Nat → M.obj) a,
    ∃ b, ∀ x, M.mem x b ↔ M.mem x a ∧ p.holds M.mem (push x s)
  replacement : ∀ (p : Formula) (s : Nat → M.obj) a,
    (∀ x, M.mem x a → ∃ y, p.holds M.mem (push y (push x s)) ∧
      ∀ z, p.holds M.mem (push z (push x s)) → z = y) →
    ∃ b, ∀ y, M.mem y b ↔ ∃ x, M.mem x a ∧ p.holds M.mem (push y (push x s))

def D (M : Sets.{0}) (P : (Nat → M.obj) → Prop) : Prop :=
  ∃ p : Formula, ∀ s, p.holds M.mem s ↔ P s

namespace D
variable {P Q : (Nat → M.obj) → Prop}

theorem atom (M : Sets.{0}) (i j : Nat) :
    D M (fun s => M.mem (s i) (s j)) := ⟨.mem i j,fun _ => Iff.rfl⟩

theorem equal (M : Sets.{0}) (i j : Nat) :
    D M (fun s => s i = s j) := ⟨.eq i j,fun _ => Iff.rfl⟩

theorem congr (h : D M P) (e : ∀ s, P s ↔ Q s) : D M Q :=
  let ⟨p,hp⟩ := h
  ⟨p,fun s => (hp s).trans (e s)⟩

theorem imp (h : D M P) (k : D M Q) : D M (fun s => P s → Q s) :=
  let ⟨p,hp⟩ := h
  let ⟨q,hq⟩ := k
  ⟨.imp p q,fun s => imp_congr (hp s) (hq s)⟩

theorem neg (h : D M P) : D M (fun s => ¬ P s) :=
  h.imp (Q := fun _ => False) ⟨.bot,fun _ => Iff.rfl⟩

theorem both (h : D M P) (k : D M Q) : D M (fun s => P s ∧ Q s) :=
  let ⟨p,hp⟩ := h
  let ⟨q,hq⟩ := k
  ⟨Syntax.both p q,fun s => (Syntax.holds_both M s p q).trans (and_congr (hp s) (hq s))⟩

theorem either (h : D M P) (k : D M Q) : D M (fun s => P s ∨ Q s) :=
  let ⟨p,hp⟩ := h
  let ⟨q,hq⟩ := k
  ⟨Syntax.either p q,fun s => (Syntax.holds_either M s p q).trans (or_congr (hp s) (hq s))⟩

theorem iff (h : D M P) (k : D M Q) : D M (fun s => P s ↔ Q s) :=
  let ⟨p,hp⟩ := h
  let ⟨q,hq⟩ := k
  ⟨Syntax.iffF p q,fun s => (Syntax.holds_iff M s p q).trans (iff_congr (hp s) (hq s))⟩

theorem every {R : (Nat → M.obj) → M.obj → Prop}
    (h : D M (fun s => R (fun i => s (i+1)) (s 0))) : D M (fun s => ∀ x, R s x) :=
  let ⟨p,hp⟩ := h
  ⟨.all p,fun s => forall_congr' fun x => hp (push x s)⟩

theorem some {R : (Nat → M.obj) → M.obj → Prop}
    (h : D M (fun s => R (fun i => s (i+1)) (s 0))) : D M (fun s => ∃ x, R s x) :=
  let ⟨p,hp⟩ := h
  ⟨Syntax.ex p,fun s => (Syntax.holds_ex M s p).trans (exists_congr fun x => hp (push x s))⟩

theorem sub (M : Sets.{0}) (i j : Nat) : D M (fun s => M.sub (s i) (s j)) :=
  every (R := fun s x => M.mem x (s i) → M.mem x (s j))
    ((atom M 0 (i+1)).imp (atom M 0 (j+1)))

theorem pairEq (ext : ValOperations M) (i j k : Nat) :
    D M (fun s => s i = M.pair (s j) (s k)) := by
  apply (every (R := fun s x => M.mem x (s i) ↔ x = s j ∨ x = s k)
    ((atom M 0 (i+1)).iff ((equal M 0 (j+1)).either (equal M 0 (k+1))))).congr
  intro s
  exact ⟨fun h => ext.ext _ _ fun x => (h x).trans (ext.pair_spec _ _ _).symm,
    fun h x => h.symm ▸ ext.pair_spec _ _ x⟩

theorem orderedEq (ext : ValOperations M) (i j k : Nat) :
    D M (fun s => s i = M.ordered (s j) (s k)) := by
  have h : D M (fun s => ∃ u v, u = M.pair (s j) (s j) ∧
      v = M.pair (s j) (s k) ∧ s i = M.pair u v) := by
    apply some
    apply some
    exact (pairEq ext 1 (j+2) (j+2)).both
      ((pairEq ext 0 (j+2) (k+2)).both (pairEq ext (i+2) 1 0))
  exact h.congr (fun _ => ⟨fun ⟨_,_,rfl,rfl,e⟩ => e,fun e => ⟨_,_,rfl,rfl,e⟩⟩)

theorem atPair (ext : ValOperations M) (i j k : Nat) :
    D M (fun s => M.atPair (s i) (s j) (s k)) := by
  have h : D M (fun s => ∃ z, z = M.ordered (s j) (s k) ∧ M.mem z (s i)) := by
    apply some
    exact (orderedEq ext 0 (j+1) (k+1)).both (atom M 0 (i+1))
  exact h.congr fun _ => ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩

end D

macro "weak16410" : tactic => `(tactic|
  repeat first | apply D.atom | apply D.equal | apply D.atPair | apply D.orderedEq
               | apply D.sub | apply D.pairEq | apply D.both | apply D.either
               | apply D.iff | apply D.neg | apply D.imp | apply D.some | apply D.every)

def env (x : M.obj) : Nat → M.obj := fun _ => x

theorem cut (law : Fragment M) (A : M.obj) (s : Nat → M.obj)
    (R : (Nat → M.obj) → Prop) (d : D M R) :
    ∃ B, ∀ x, M.mem x B ↔ M.mem x A ∧ R (push x s) := by
  obtain ⟨p,code⟩ := d
  obtain ⟨B,hB⟩ := law.separation p s A
  exact ⟨B,fun x => (hB x).trans (and_congr_right fun _ => code _)⟩

theorem nonempty_ne (law : Fragment M) {A x : M.obj} (h : M.mem x A) :
    A ≠ M.empty :=
  fun e => law.empty_spec x (e ▸ h)

theorem not_self (law : Fragment M) (a : M.obj) : ¬ M.mem a a := by
  intro h
  have one := (law.pair_spec a a a).mpr (.inl rfl)
  obtain ⟨x,hx,min⟩ := law.foundation (M.singleton a) (nonempty_ne law one)
  have e := ((law.pair_spec a a x).mp hx).elim id id
  exact min a (e.symm ▸ h) one

def adjoin (M : Sets.{0}) (A x : M.obj) := M.sUnion (M.pair A (M.singleton x))

theorem adjoin_iff (law : Fragment M) (A x z : M.obj) :
    M.mem z (adjoin M A x) ↔ M.mem z A ∨ z = x := by
  rw [adjoin,law.union_spec]
  constructor
  · rintro ⟨b,hb,hz⟩
    rcases (law.pair_spec _ _ _).mp hb with rfl|rfl
    · exact .inl hz
    · exact .inr (((law.pair_spec x x z).mp hz).elim id id)
  · rintro (h|rfl)
    · exact ⟨A,(law.pair_spec _ _ _).mpr (.inl rfl),h⟩
    · exact ⟨M.singleton z,(law.pair_spec _ _ _).mpr (.inr rfl),(law.pair_spec _ _ _).mpr (.inl rfl)⟩

/-- App-free actual graph description, useful before having obtained the
Skolem application law for a specific graph. -/
def Graph (M : Sets.{0}) (D A f : M.obj) : Prop :=
  (∀ z, M.mem z f → ∃ x y, M.mem x D ∧ M.mem y A ∧ z = M.ordered x y) ∧
  ∀ x, M.mem x D → ∃! y, M.atPair f x y

theorem Graph.fields (law : ValOperations M) {D A f x y : M.obj} (h : Graph M D A f)
    (e : M.atPair f x y) : M.mem x D ∧ M.mem y A := by
  obtain ⟨u,v,hu,hv,eq⟩ := h.1 _ e
  obtain ⟨rfl,rfl⟩ := law.ordered_injective eq
  exact ⟨hu,hv⟩

theorem Graph.toMap (law : ValOperations M) {D A f : M.obj} (h : Graph M D A f) :
    M.Map f D A := by
  constructor
  · intro z hz
    obtain ⟨x,y,hx,_,e⟩ := h.1 z hz
    have entry : M.atPair f x y := by
      unfold Sets.atPair
      exact e ▸ hz
    obtain ⟨w,_,uniq⟩ := h.2 x hx
    have ey := law.application f x y entry (fun t ht => (uniq t ht).trans (uniq y entry).symm)
    exact ⟨x,hx,ey.symm ▸ e⟩
  · intro x hx
    obtain ⟨y,entry,uniq⟩ := h.2 x hx
    have e := law.application f x y entry uniq
    exact e.symm ▸ ⟨(h.fields law entry).2,entry⟩

theorem Graph.app_eq (law : ValOperations M) {D A f x y : M.obj} (h : Graph M D A f)
    (e : M.atPair f x y) : M.app f x = y := by
  obtain ⟨w,_,uniq⟩ := h.2 x (h.fields law e).1
  exact law.application f x y e (fun t ht => (uniq t ht).trans (uniq y e).symm)

theorem D.graph (law : ValOperations M) (δ A f : Nat) :
    Weak.D M (fun s => Graph M (s δ) (s A) (s f)) := by
  unfold Graph ExistsUnique
  exact D.both
    (D.every (R := fun s z => M.mem z (s f) → ∃ x y, M.mem x (s δ) ∧ M.mem y (s A) ∧
      z = M.ordered x y)
      ((D.atom M 0 (f+1)).imp (D.some (D.some
        ((D.atom M 1 (δ+3)).both ((D.atom M 0 (A+3)).both (D.orderedEq law 2 1 0)))))))
    (D.every (R := fun s x => M.mem x (s δ) → ∃ y, M.atPair (s f) x y ∧
      ∀ z, M.atPair (s f) x z → z = y)
      ((D.atom M 0 (δ+1)).imp (D.some ((D.atPair law (f+2) 1 0).both
        (D.every ((D.atPair law (f+3) 2 0).imp (D.equal M 0 1)))))))

abbrev Relation (M : Sets.{0}) := (Nat → M.obj) → M.obj → M.obj → Prop

def Coded (M : Sets.{0}) (R : Relation M) : Prop :=
  ∀ (ι : Nat → Nat) (x y : Nat), D M (fun s => R (fun n => s (ι n)) (s x) (s y))

/-- The precise substitute for a Choice-based selector: when outputs
are already unique, Replacement gives a real internal graph. -/
theorem functional_graph (law : Fragment M) (A B : M.obj)
    {R : Relation M} (d : Coded M R) (s : Nat → M.obj)
    (total : ∀ x, M.mem x A → ∃! y, R s x y)
    (bound : ∀ x y, M.mem x A → R s x y → M.mem y B) :
    ∃ f, Graph M A B f ∧ ∀ x, M.mem x A → ∀ y, M.atPair f x y ↔ R s x y := by
  have code : D M (fun e => ∃ y, R (fun i => e (i+2)) (e 1) y ∧ e 0 = M.ordered (e 1) y) := by
    apply D.some
    exact (d (fun i => i+3) 2 0).both (D.orderedEq law.toValOperations 1 2 0)
  obtain ⟨φ,hφ⟩ := code
  obtain ⟨f,spec⟩ := law.replacement φ s A (by
    intro x hx
    obtain ⟨y,hy,unique⟩ := total x hx
    refine ⟨M.ordered x y,(hφ _).mpr ⟨y,hy,rfl⟩,?_⟩
    intro t ht
    obtain ⟨z,hz,e⟩ := (hφ _).mp ht
    exact e.trans (congrArg (M.ordered x) (unique z hz)))
  have read (z) : M.mem z f ↔ ∃ x y, M.mem x A ∧ R s x y ∧ z = M.ordered x y := by
    constructor
    · intro hz
      obtain ⟨x,hx,h⟩ := (spec z).mp hz
      obtain ⟨y,hy,e⟩ := (hφ _).mp h
      exact ⟨x,y,hx,hy,e⟩
    · rintro ⟨x,y,hx,hy,e⟩
      exact (spec z).mpr ⟨x,hx,(hφ _).mpr ⟨y,hy,e⟩⟩
  have pair (x) (hx : M.mem x A) (y) : M.atPair f x y ↔ R s x y := by
    constructor
    · intro h
      obtain ⟨u,v,_,q,e⟩ := (read _).mp h
      obtain ⟨rfl,rfl⟩ := law.toValOperations.ordered_injective e
      exact q
    · intro h
      exact (read _).mpr ⟨x,y,hx,h,rfl⟩
  exact ⟨f,⟨fun z hz => by
    obtain ⟨x,y,hx,hy,e⟩ := (read z).mp hz
    exact ⟨x,y,hx,bound x y hx hy,e⟩,fun x hx =>
    by
      obtain ⟨y,hy,u⟩ := total x hx
      exact ⟨y,(pair x hx y).mpr hy,fun z hz => u z ((pair x hx z).mp hz)⟩⟩,pair⟩

theorem concrete_fragment {V : ZFCModel.{0}} (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) :
    Fragment (cohenQuotientSets cover g) := by
  refine ⟨concrete_cohen_val_operations cover g,?_ ,?_ ,?_ ,?_ ,?_⟩
  · intro x h
    obtain ⟨u,p,_,e,_⟩ := (g.members x V.empty).mp h
    exact V.laws.empty_spec (V.ordered u p) e
  · intro a x
    exact (BinaryNames.cohen_quotient_union g a).choose_spec x
  · intro a nea
    exact BinaryNames.cohen_quotient_foundation_of_ne_empty cover g a nea
  · exact BinaryNames.cohen_quotient_separation cover g
  · exact cohen_quotient_replacement cover g

end IU16410.CohenRealization.Weak

#print axioms IU16410.CohenRealization.Weak.functional_graph
#print axioms IU16410.CohenRealization.Weak.concrete_fragment
