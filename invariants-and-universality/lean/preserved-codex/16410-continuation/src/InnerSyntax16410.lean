import InnerSuccessors16410
/-! First-order tests on the actual inner subtype. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
noncomputable section
namespace IU16410.Construct
open ZFCModel
variable {M : ZFCModel.{0}} {P Q : (Nat → Obj M) → Prop}

def Test (M : ZFCModel.{0}) (P : (Nat → Obj M) → Prop) :=
  ∃ p : Formula, ∀ s, p.holds (mem M) s ↔ P s

namespace Test
theorem atom (M : ZFCModel.{0}) (i j : Nat) : Test M (fun s => mem M (s i) (s j)) :=
  ⟨.mem i j,fun _ => Iff.rfl⟩
theorem eq (M : ZFCModel.{0}) (i j : Nat) : Test M (fun s => s i=s j) :=
  ⟨.eq i j,fun _ => Iff.rfl⟩
theorem imp (h : Test M P) (g : Test M Q) : Test M (fun s => P s → Q s) := by
  obtain ⟨p,u⟩ := h;obtain ⟨q,v⟩ := g
  exact ⟨.imp p q,fun s => imp_congr (u s) (v s)⟩
theorem neg (h : Test M P) : Test M (fun s => ¬P s) :=
  h.imp (Q := fun _ => False) ⟨.bot,fun _ => Iff.rfl⟩
theorem both (h : Test M P) (g : Test M Q) : Test M (fun s => P s ∧ Q s) := by
  obtain ⟨p,u⟩ := h;obtain ⟨q,v⟩ := g
  refine ⟨conj p q,fun s => ?_⟩
  simp only [conj,Formula.holds,u,v];tauto
theorem either (h : Test M P) (g : Test M Q) : Test M (fun s => P s ∨ Q s) := by
  obtain ⟨p,u⟩ := h;obtain ⟨q,v⟩ := g
  refine ⟨disj p q,fun s => ?_⟩
  simp only [disj,Formula.holds,u,v];tauto
theorem iff (h : Test M P) (g : Test M Q) : Test M (fun s => P s ↔ Q s) := by
  obtain ⟨p,u⟩ := (h.imp g).both (g.imp h)
  exact ⟨p,fun s => (u s).trans iff_iff_implies_and_implies.symm⟩
theorem congr (h : Test M P) (e : ∀ s, P s ↔ Q s) : Test M Q := by
  obtain ⟨p,u⟩ := h;exact ⟨p,fun s => (u _).trans (e s)⟩
theorem every {R : (Nat → Obj M) → Obj M → Prop}
    (h : Test M (fun s => R (fun i => s (i+1)) (s 0))) : Test M (fun s => ∀ x, R s x) := by
  obtain ⟨p,u⟩ := h;exact ⟨.all p,fun s => forall_congr' fun x => u (push x s)⟩
theorem some {R : (Nat → Obj M) → Obj M → Prop}
    (h : Test M (fun s => R (fun i => s (i+1)) (s 0))) : Test M (fun s => ∃ x, R s x) :=
  (every (R := fun s x => ¬R s x) h.neg).neg.congr fun _ => by simp

theorem pair (M : ZFCModel.{0}) (z x y : Nat) :
    Test M (fun s => s z=pairL M (s x) (s y)) := by
  have d : Test M (fun s => ∀ i, mem M i (s z) ↔ i=s x ∨ i=s y) := by
    apply every; apply iff;apply atom;apply either <;> apply eq
  exact d.congr fun _ => ⟨fun e => obj_ext _ _ (fun t => (e t).trans (obj_pair _ _ _).symm),
    fun h t => by rw [h,obj_pair]⟩

def ordPair (M : ZFCModel.{0}) (x y : Obj M) := pairL M (pairL M x x) (pairL M x y)
def hit (M : ZFCModel.{0}) (f x y : Obj M) := mem M (ordPair M x y) f

theorem ordered (M : ZFCModel.{0}) (z x y : Nat) :
    Test M (fun s => s z=ordPair M (s x) (s y)) := by
  have d : Test M (fun s => ∃ a b, a=pairL M (s x) (s x) ∧ b=pairL M (s x) (s y) ∧
      s z=pairL M a b) := by
    apply some;apply some;apply both;apply pair;apply both <;> apply pair
  exact d.congr fun _ => ⟨fun ⟨_,_,rfl,rfl,h⟩ => h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

theorem atp (M : ZFCModel.{0}) (f x y : Nat) :
    Test M (fun s => hit M (s f) (s x) (s y)) := by
  have d : Test M (fun s => ∃ a, a=ordPair M (s x) (s y) ∧ mem M a (s f)) := by
    apply some;apply both;apply ordered;apply atom
  exact d.congr fun _ => ⟨fun ⟨_,rfl,t⟩ => t,fun t => ⟨_,rfl,t⟩⟩
end Test
open Test

macro "inner16410" : tactic => `(tactic|
  repeat first | apply Test.atom | apply Test.eq | apply Test.ordered | apply Test.atp
               | apply Test.both | apply Test.either | apply Test.iff | apply Test.neg
               | apply Test.imp | apply Test.every | apply Test.some)

theorem test_ord (M : ZFCModel.{0}) (i : Nat) :
    Test M (fun s => M.Ordinal (s i).val) := by
  have w : Test M (fun s =>
    (∀ a, mem M a (s i) → ∀ b, mem M b a → mem M b (s i)) ∧
    (∀ a, mem M a (s i) → ∀ b, mem M b a → ∀ c, mem M c b → mem M c a) ∧
    (∀ a b, mem M a (s i) → mem M b (s i) → a=b ∨ mem M a b ∨ mem M b a)) := by inner16410
  exact w.congr fun s => inner_ord (s i) (s i) (s i) (s i)

theorem test_equi (M : ZFCModel.{0}) (i j : Nat) :
    Test M (fun s => equiL M (s i).val (s j).val) := by
  have w : Test M (fun s => ∃ f,
    (∀ z, mem M z f → ∃ x y, mem M x (s i) ∧ mem M y (s j) ∧ z=ordPair M x y) ∧
    (∀ x, mem M x (s i) → ∃ y, mem M y (s j) ∧ hit M f x y ∧
      ∀ z, hit M f x z → z=y) ∧
    (∀ x z y, hit M f x y → hit M f z y → x=z) ∧
    (∀ y, mem M y (s j) → ∃ x, mem M x (s i) ∧ hit M f x y)) := by inner16410
  apply w.congr
  intro s
  constructor
  · rintro ⟨f,p,q,r,t⟩
    have rel : M.Rel (s i).val (s j).val f.val (M.atPair f.val) := by
      refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
      intro z m
      obtain ⟨x,y,a,b,e⟩ := p ⟨z,inL_down f.2 m⟩ m
      exact ⟨_,_,a,b,congrArg Subtype.val e⟩
    obtain ⟨m,h⟩ := rel.map (by
      intro x u
      obtain ⟨y,b,a,e⟩ := q ⟨x,inL_down (s i).2 u⟩ u
      exact ⟨y.val,b,a,fun z n v => congrArg Subtype.val (e ⟨z,inL_down (s j).2 n⟩ v)⟩)
    refine ⟨_,f.2,m,?_,?_⟩
    · intro x z a b e
      exact congrArg Subtype.val (r ⟨x,inL_down (s i).2 a⟩ ⟨z,inL_down (s i).2 b⟩
        ⟨_,inL_down (s j).2 (m.2 _ a).1⟩ (h x a) (by
          change M.atPair f.val z (M.app f.val x);rw [e];exact h z b))
    intro y b
    obtain ⟨x,a,c⟩ := t ⟨y,inL_down (s j).2 b⟩ b
    exact ⟨x.val,a,map_at m c⟩
  rintro ⟨f,v,m,g,o⟩
  refine ⟨⟨f,v⟩,?_,?_,?_,?_⟩
  · intro z a
    obtain ⟨x,b,e⟩ := m.1 z.val a
    exact ⟨⟨x,inL_down (s i).2 b⟩,⟨_,inL_down (s j).2 (m.2 x b).1⟩,
      b,(m.2 x b).1,Subtype.ext e⟩
  · intro x a
    exact ⟨⟨_,inL_down (s j).2 (m.2 x.val a).1⟩,(m.2 _ a).1,(m.2 _ a).2,
      fun _ c => Subtype.ext (map_at m c).symm⟩
  · intro x z y a b
    exact Subtype.ext (g x.val z.val (pair_domain m a).1 (pair_domain m b).1
      ((map_at m a).trans (map_at m b).symm))
  intro y h
  obtain ⟨x,a,e⟩ := o _ h
  exact ⟨⟨_,inL_down (s i).2 a⟩,a,by change M.atPair f x y.val;rw [← e];exact (m.2 _ a).2⟩

theorem test_card (M : ZFCModel.{0}) (i : Nat) :
    Test M (fun s => cardL M (s i).val) := by
  have d : Test M (fun s => M.Ordinal (s i).val ∧
      ∀ x, mem M x (s i) → ¬equiL M x.val (s i).val) := by
    apply Test.both (test_ord M i);apply Test.every;apply Test.imp;apply Test.atom
    apply Test.neg;apply test_equi
  exact d.congr fun s => and_congr Iff.rfl
    ⟨fun h x m => h ⟨x,inL_down (s i).2 m⟩ m,fun h _ m => h _ m⟩
end IU16410.Construct
