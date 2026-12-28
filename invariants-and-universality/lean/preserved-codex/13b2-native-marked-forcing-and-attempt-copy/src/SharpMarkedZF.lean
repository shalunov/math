import SharpMarkedReplacement
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom

def SharpMarkedDomain (V : ZFCModel.{0}) (Par : V.obj) :=
  {x : V.obj // sharpLiteralConstructible V Par x}

namespace SharpMarkedDomain
variable {V : ZFCModel.{0}} {Par : V.obj}
def rel (x y : SharpMarkedDomain V Par) : Prop := V.mem x.val y.val

theorem holds_subtype (f : Formula) (s : Nat → SharpMarkedDomain V Par) :
    f.holds rel s ↔ sharpClassSat V.mem (sharpLiteralConstructible V Par) (fun k => (s k).val) f := by
  induction f generalizing s with
  | eq i j => exact ⟨fun h => congrArg Subtype.val h,Subtype.ext⟩
  | mem i j => rfl
  | bot => rfl
  | imp p q hp hq => exact imp_congr (hp _) (hq _)
  | all p hp =>
    have eq (a : SharpMarkedDomain V Par) :
        (fun i => (push a s i).val) = push a.val (fun k => (s k).val) := by
      funext i
      cases i <;> rfl
    constructor
    · intro h a ac
      have := (hp (push ⟨a,ac⟩ s)).mp (h ⟨a,ac⟩)
      rwa [eq ⟨a,ac⟩] at this
    · intro h a
      apply (hp _).mpr
      rw [eq]
      exact h a.val a.property

theorem members (a : SharpMarkedDomain V Par) {x : V.obj} (h : V.mem x a.val) :
    sharpLiteralConstructible V Par x :=
  sharp_literal_constructible_transitive V Par _ _ a.property h

theorem ordinal_exact (a : SharpMarkedDomain V Par) :
    ((∀ x y, rel x a → rel y x → rel y a) ∧
      (∀ x, rel x a → ∀ y z, rel y x → rel z y → rel z x) ∧
      (∀ x y, rel x a → rel y a → x = y ∨ rel x y ∨ rel y x)) ↔ V.Ordinal a.val := by
  constructor
  · rintro ⟨t,s,l⟩
    refine ⟨?_,?_,?_⟩
    · intro x hx y hy
      let x' : SharpMarkedDomain V Par := ⟨x,a.members hx⟩
      exact t x' ⟨y,x'.members hy⟩ hx hy
    · intro x hx y hy z hz
      let x' : SharpMarkedDomain V Par := ⟨x,a.members hx⟩
      let y' : SharpMarkedDomain V Par := ⟨y,x'.members hy⟩
      exact s x' hx y' ⟨z,y'.members hz⟩ hy hz
    · intro x y hx hy
      exact (l ⟨x,a.members hx⟩ ⟨y,a.members hy⟩ hx hy).imp (congrArg Subtype.val) id
  · rintro ⟨t,s,l⟩
    exact ⟨fun x y hx hy => t x.val hx y.val hy,
      fun x hx y z hy hz => s x.val hx y.val hy z.val hz,
      fun x y hx hy => (l x.val y.val hx hy).imp Subtype.ext id⟩

theorem sharp_marked_empty_ordinal (V : ZFCModel.{0}) : V.Ordinal V.empty :=
  ⟨fun _ h => (V.laws.empty_spec _ h).elim,fun _ h => (V.laws.empty_spec _ h).elim,
    fun _ _ h => (V.laws.empty_spec _ h).elim⟩

def empty (V : ZFCModel.{0}) (Par : V.obj) : SharpMarkedDomain V Par :=
  ⟨V.empty,sharp_literal_constructible_all_ordinals V Par (sharp_marked_empty_ordinal V)⟩

structure ZF (V : ZFCModel.{0}) (Par : V.obj) : Prop where
  ext : ∀ a b : SharpMarkedDomain V Par, (∀ x, rel x a ↔ rel x b) → a = b
  empty_spec : ∀ x : SharpMarkedDomain V Par, ¬ rel x (empty V Par)
  pair : ∀ a b : SharpMarkedDomain V Par, ∃ d : SharpMarkedDomain V Par, ∀ x, rel x d ↔ x = a ∨ x = b
  union : ∀ a : SharpMarkedDomain V Par, ∃ u : SharpMarkedDomain V Par, ∀ x,
    rel x u ↔ ∃ b, rel b a ∧ rel x b
  power : ∀ a : SharpMarkedDomain V Par, ∃ u : SharpMarkedDomain V Par, ∀ x,
    rel x u ↔ ∀ y, rel y x → rel y a
  infinity : ∃ ω : SharpMarkedDomain V Par, rel (empty V Par) ω ∧
    ∀ x, rel x ω → ∃ y, rel y ω ∧ ∀ z, rel z y ↔ rel z x ∨ z = x
  foundation : ∀ a : SharpMarkedDomain V Par, a ≠ empty V Par →
    ∃ b, rel b a ∧ ∀ x, rel x b → ¬ rel x a
  separation : ∀ (f : Formula) (s : Nat → SharpMarkedDomain V Par) (a : SharpMarkedDomain V Par),
    ∃ b : SharpMarkedDomain V Par, ∀ x, rel x b ↔ rel x a ∧ f.holds rel (push x s)
  replacement : ∀ (f : Formula) (s : Nat → SharpMarkedDomain V Par) (a : SharpMarkedDomain V Par),
    (∀ x, rel x a → ∃ y, f.holds rel (push y (push x s)) ∧
      ∀ z, f.holds rel (push z (push x s)) → z = y) →
    ∃ b : SharpMarkedDomain V Par, ∀ y, rel y b ↔ ∃ x, rel x a ∧ f.holds rel (push y (push x s))

theorem actual_ZF (V : ZFCModel.{0}) (Par : V.obj) : ZF V Par := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply V.laws.ext
    exact fun x => ⟨fun xa => (h ⟨x,a.members xa⟩).mp xa,fun xb => (h ⟨x,b.members xb⟩).mpr xb⟩
  · exact fun x => V.laws.empty_spec x.val
  · intro a b
    refine ⟨⟨V.pair a.val b.val,sharp_marked_pair a.property b.property⟩,fun x => ?_⟩
    exact (V.laws.pair_spec _ _ _).trans ⟨fun h => h.imp Subtype.ext Subtype.ext,fun h =>
      h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
  · intro a
    refine ⟨⟨V.sUnion a.val,sharp_marked_union a.property⟩,fun x => ?_⟩
    exact (V.laws.union_spec _ _).trans ⟨fun ⟨b,hb,hx⟩ => ⟨⟨b,a.members hb⟩,hb,hx⟩,
      fun ⟨b,hb,hx⟩ => ⟨b.val,hb,hx⟩⟩
  · intro a
    obtain ⟨p,pc,rp⟩ := sharp_marked_internal_power a.property
    exact ⟨⟨p,pc⟩,fun x => (rp x.val).trans
      ⟨fun ⟨_,h⟩ y hy => h _ hy,fun h => ⟨x.property,fun y hy => h ⟨y,x.members hy⟩ hy⟩⟩⟩
  · refine ⟨⟨V.omega,sharp_literal_constructible_all_ordinals V Par V.omega_ord⟩,V.laws.infinity.1.1,?_⟩
    intro x hx
    have hs := V.laws.infinity.1.2 _ hx
    exact ⟨⟨V.succ x.val,sharp_literal_constructible_all_ordinals V Par (ord_mem V.omega_ord hs)⟩,hs,
      fun z => (V.mem_succ _ _).trans ⟨fun h => h.imp id Subtype.ext,fun h =>
        h.imp id (congrArg Subtype.val)⟩⟩
  · intro a ne
    obtain ⟨b,ba,s⟩ := V.laws.foundation a.val (fun eq => ne (Subtype.ext eq))
    exact ⟨⟨b,a.members ba⟩,ba,fun x => s x.val⟩
  · intro f s a
    let w := fun i => (s i).val
    obtain ⟨b,bc,rb⟩ := sharp_marked_separation V Par a.val a.property f w (fun i _ => (s i).property)
    refine ⟨⟨b,bc⟩,fun x => (rb x.val).trans (and_congr_right fun _ => ?_)⟩
    have e : (fun i => (push x s i).val) = push x.val w := by funext i; cases i <;> rfl
    exact (e ▸ holds_subtype f (push x s)).symm
  · intro f s a funn
    let w := fun i => (s i).val
    have eval (x y : SharpMarkedDomain V Par) :
        f.holds rel (push y (push x s)) ↔ sharpClassSat V.mem
          (sharpLiteralConstructible V Par) (push y.val (push x.val w)) f := by
      have e : (fun i => (push y (push x s) i).val) = push y.val (push x.val w) := by
        funext i; cases i with | zero => rfl | succ i => cases i <;> rfl
      exact e ▸ holds_subtype f (push y (push x s))
    have func (x : V.obj) (xa : V.mem x a.val) :
        ∃ y, sharpLiteralConstructible V Par y ∧
        sharpClassSat V.mem (sharpLiteralConstructible V Par) (push y (push x w)) f ∧
        ∀ z, sharpLiteralConstructible V Par z →
          sharpClassSat V.mem (sharpLiteralConstructible V Par) (push z (push x w)) f → z = y := by
      let x' : SharpMarkedDomain V Par := ⟨x,a.members xa⟩
      obtain ⟨y,hy,uniq⟩ := funn x' xa
      exact ⟨y.val,y.property,(eval _ _).mp hy,fun z zc hz =>
        congrArg Subtype.val (uniq ⟨z,zc⟩ ((eval x' ⟨z,zc⟩).mpr hz))⟩
    obtain ⟨b,bc,rb⟩ := sharp_marked_replacement V Par a.val a.property f w (fun i _ => (s i).property) func
    refine ⟨⟨b,bc⟩,fun y => (rb y.val).trans ?_⟩
    exact ⟨fun ⟨_,x,xa,h⟩ => ⟨⟨x,a.members xa⟩,xa,(eval ⟨x,a.members xa⟩ y).mpr h⟩,
      fun ⟨x,xa,h⟩ => ⟨y.property,x.val,xa,(eval x y).mp h⟩⟩
end SharpMarkedDomain
end IU13B2.Dyadic.InternalTree.Loom
