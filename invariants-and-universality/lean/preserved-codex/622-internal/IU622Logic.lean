import CohenModel

/-!
Internal constructions for §6.2.2.  This module uses only pure membership
and the definitional extensions in CohenModel.  No external choice of members
of a family of nonempty sets is used to form an internal set.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 2048

open IU16410
universe u
namespace IU622
variable (M : Sets.{u})

/-- ZF in the public membership language. The three unused distinguished
ordinals of the parent signature are unconstrained. -/
structure ZF : Prop where
  ext : ∀ a b, (∀ x, M.mem x a ↔ M.mem x b) → a = b
  empty : ∀ x, ¬ M.mem x M.empty
  pair : ∀ a b x, M.mem x (M.pair a b) ↔ x = a ∨ x = b
  union : ∀ a x, M.mem x (M.sUnion a) ↔ ∃ b, M.mem b a ∧ M.mem x b
  power : ∀ a x, M.mem x (M.power a) ↔ M.sub x a
  infinity : M.inductiveSet M.omega ∧ ∀ a, M.inductiveSet a → M.sub M.omega a
  foundation : ∀ a, a ≠ M.empty → ∃ b, M.mem b a ∧ ∀ x, M.mem x b → ¬ M.mem x a
  separation : ∀ (p : Formula) (s : Nat → M.obj) a,
    ∃ b, ∀ x, M.mem x b ↔ M.mem x a ∧ p.holds M.mem (push x s)
  replacement : ∀ (p : Formula) (s : Nat → M.obj) a,
    (∀ x, M.mem x a → ∃ y, p.holds M.mem (push y (push x s)) ∧
      ∀ z, p.holds M.mem (push z (push x s)) → z = y) →
    ∃ b, ∀ y, M.mem y b ↔ ∃ x, M.mem x a ∧ p.holds M.mem (push y (push x s))
  application : ∀ f x y, M.atPair f x y → (∀ z, M.atPair f x z → z = y) → M.app f x = y

variable {M} {A : Type u}

/-- A family of assignments. Auxiliary indices need not be internal. -/
structure Env (M : Sets.{u}) (A : Type u) where
  get : A → Nat → M.obj

def Env.up (e : Env M A) : Env M (A × M.obj) := ⟨fun a => push a.2 (e.get a.1)⟩
def V (e : Env M A) (x : A → M.obj) : Prop := ∃ i, ∀ a, e.get a i = x a
def D (e : Env M A) (p : A → Prop) : Prop :=
  ∃ f : Formula, ∀ a, f.holds M.mem (e.get a) ↔ p a

variable {e : Env M A} {x y z : A → M.obj} {p q : A → Prop}
theorem V.up (h : V e x) : V e.up (fun a => x a.1) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i+1, fun a => hi a.1⟩

theorem last (e : Env M A) : V e.up (fun a => a.2) := ⟨0, fun _ => rfl⟩

theorem V.eq (h : V e x) (k : V e y) : D e (fun a => x a = y a) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := k
  exact ⟨.eq i j, fun a => by change e.get a i = e.get a j ↔ _; rw [hi,hj]⟩

theorem V.mem (h : V e x) (k : V e y) : D e (fun a => M.mem (x a) (y a)) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := k
  exact ⟨.mem i j, fun a => by change M.mem (e.get a i) (e.get a j) ↔ _; rw [hi,hj]⟩

theorem D.congr (h : D e p) (k : ∀ a, p a ↔ q a) : D e q := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,fun a => (hf a).trans (k a)⟩

theorem D.imp (h : D e p) (k : D e q) : D e (fun a => p a → q a) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  exact ⟨.imp f g, fun a => imp_congr (hf a) (hg a)⟩

theorem D.neg (h : D e p) : D e (fun a => ¬p a) := h.imp (q:=fun _ => False) ⟨.bot, fun _ => Iff.rfl⟩

theorem D.and (h : D e p) (k : D e q) : D e (fun a => p a ∧ q a) :=
  (h.imp k.neg).neg.congr fun _ => by exact ⟨fun H =>
    ⟨Classical.byContradiction fun hp => H fun a => (hp a).elim,
     Classical.byContradiction fun hq => H fun _ => hq⟩, fun H n => n H.1 H.2⟩

theorem D.or (h : D e p) (k : D e q) : D e (fun a => p a ∨ q a) :=
  (h.neg.imp k).congr fun a =>
    ⟨fun H => (Classical.em (p a)).elim Or.inl (fun n => Or.inr (H n)),
     fun H n => H.elim (fun z => (n z).elim) id⟩

theorem D.iff (h : D e p) (k : D e q) : D e (fun a => p a ↔ q a) :=
  ((h.imp k).and (k.imp h)).congr fun _ => ⟨fun H => ⟨H.1,H.2⟩,fun H => ⟨H.mp,H.mpr⟩⟩

theorem D.all {r : A → M.obj → Prop}
    (h : D e.up (fun a => r a.1 a.2)) : D e (fun a => ∀ b, r a b) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨.all f,fun a => forall_congr' fun b => hf (a,b)⟩

theorem D.ex {r : A → M.obj → Prop}
    (h : D e.up (fun a => r a.1 a.2)) : D e (fun a => ∃ b, r a b) :=
  (D.all (r:=fun a b => ¬r a b) h.neg).neg.congr fun _ =>
    ⟨fun hn => Classical.byContradiction fun hh => hn fun b hb => hh ⟨b,hb⟩,
      fun ⟨b,hb⟩ hn => hn b hb⟩

/-- Bind one object parameter in a pure formula and separate. -/
theorem separate (Z : ZF M) (s : Nat → M.obj) (a : M.obj) (r : M.obj → Prop)
    (h : D (M:=M) ⟨fun x => push x s⟩ r) :
    ∃ b, ∀ x, M.mem x b ↔ M.mem x a ∧ r x := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨b,hb⟩ := Z.separation f s a
  exact ⟨b,fun x => (hb x).trans (and_congr_right fun _ => hf x)⟩

theorem V.pair (Z : ZF M) (h : V e x) (k : V e y) (l : V e z) :
    D e (fun a => z a = M.pair (x a) (y a)) := by
  have b := last e
  have r := (b.mem l.up).iff ((b.eq h.up).or (b.eq k.up))
  apply (D.all (r:=fun a t => M.mem t (z a) ↔ t = x a ∨ t = y a) r).congr
  intro a
  exact ⟨fun H => Z.ext _ _ fun t => (H t).trans (Z.pair _ _ _).symm,
         fun H t => by rw [H]; exact Z.pair _ _ _⟩

theorem V.ordered (Z : ZF M) (h : V e x) (k : V e y) (l : V e z) :
    D e (fun a => z a = M.ordered (x a) (y a)) := by
  have g : D e (fun a => ∃ b c, b = M.pair (x a) (x a) ∧ c = M.pair (x a) (y a) ∧
      z a = M.pair b c) := by
    apply D.ex
    apply D.ex
    exact (V.pair Z h.up.up h.up.up (last e).up).and
      ((V.pair Z h.up.up k.up.up (last e.up)).and
       (V.pair Z (last e).up (last e.up) l.up.up))
  exact g.congr fun _ => ⟨fun ⟨_,_,rfl,rfl,hz⟩ => hz,fun hz => ⟨_,_,rfl,rfl,hz⟩⟩

theorem V.atPair (Z : ZF M) (l : V e z) (h : V e x) (k : V e y) :
    D e (fun a => M.atPair (z a) (x a) (y a)) := by
  have g : D e (fun a => ∃ b, b = M.ordered (x a) (y a) ∧ M.mem b (z a)) := by
    apply D.ex
    exact (V.ordered Z h.up k.up (last e)).and ((last e).mem l.up)
  exact g.congr fun _ => ⟨fun ⟨_,rfl,H⟩ => H,fun H => ⟨_,rfl,H⟩⟩

end IU622
