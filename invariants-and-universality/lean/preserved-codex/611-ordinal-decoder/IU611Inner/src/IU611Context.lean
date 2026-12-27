import IU611Scope

/-! Forming parameterized first-order definitions and instantiating the
membership schemes. An environment need only make available the finitely
many entries actually read by the witnessing formula. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}

structure Context (M : Sets.{u}) (α : Type u) where
  V : (α → M.obj) → Prop
  constant : ∀ y, V (fun _ => y)

def Context.base (M : Sets.{u}) : Context M M.obj where
  V f := f = id ∨ ∃ y, f = fun _ => y
  constant y := Or.inr ⟨y,rfl⟩

def Context.plus (E : Context M α) : Context M (α × M.obj) where
  V f := f = Prod.snd ∨ ∃ g, E.V g ∧ f = fun x => g x.1
  constant y := Or.inr ⟨_,E.constant y,rfl⟩

def D (E : Context M α) (P : α → Prop) :=
  ∃ p : Formula, ∃ s : α → Nat → M.obj, (∀ i, E.V (fun x => s x i)) ∧
    ∀ x, p.holds M.mem (s x) ↔ P x

variable {E : Context M α} {P Q : α → Prop} {a b c : α → M.obj}

theorem root : (Context.base M).V id := .inl rfl

theorem here : E.plus.V Prod.snd := .inl rfl
theorem there (h : E.V a) : E.plus.V (fun x => a x.1) := .inr ⟨a,h,rfl⟩

theorem D.congr (d : D E P) (h : ∀ x, P x ↔ Q x) : D E Q :=
  (show P = Q from funext fun x => propext (h x)) ▸ d

def zipEnv {X : Type u} (s t : Nat → X) (i : Nat) : X :=
  if i % 2 = 0 then s (i/2) else t (i/2)

theorem D.combine (h : D E P) (k : D E Q) (f : Formula → Formula → Formula)
    (op : Prop → Prop → Prop)
    (spec : ∀ p q s, (f p q).holds M.mem s ↔ op (p.holds M.mem s) (q.holds M.mem s)) :
    D E (fun x => op (P x) (Q x)) := by
  obtain ⟨p,s,hs,hp⟩ := h
  obtain ⟨q,t,ht,hq⟩ := k
  refine ⟨f (F.ren (fun i => 2*i) p) (F.ren (fun i => 2*i+1) q),
    fun x => zipEnv (s x) (t x),?_,?_⟩
  · intro i
    unfold zipEnv
    by_cases he : i % 2 = 0
    · simp only [he,ite_true]
      exact hs _
    simp only [he,ite_false]
    exact ht _
  intro x
  dsimp only
  rw [spec,←hp x,←hq x]
  have hl (i : Nat) : zipEnv (s x) (t x) (2*i) = s x i := by
    unfold zipEnv
    rw [show 2*i%2 = 0 by omega,ite_eq_left (rfl : (0:Nat)=0),show 2*i/2=i by omega]
  have hr (i : Nat) : zipEnv (s x) (t x) (2*i+1) = t x i := by
    unfold zipEnv
    rw [show (2*i+1)%2 = 1 by omega,ite_eq_right (by decide : (1:Nat) ≠ 0),
      show (2*i+1)/2=i by omega]
  rw [F.renH p (r := fun i => 2*i) hl,F.renH q (r := fun i => 2*i+1) hr]

theorem D.and (h : D E P) (k : D E Q) : D E (fun x => P x ∧ Q x) :=
  h.combine k F.conj And (fun _ _ _ => F.conjH)
theorem D.or (h : D E P) (k : D E Q) : D E (fun x => P x ∨ Q x) :=
  h.combine k F.disj Or (fun _ _ _ => F.disjH)
theorem D.iff (h : D E P) (k : D E Q) : D E (fun x => P x ↔ Q x) :=
  h.combine k F.iffP Iff (fun _ _ _ => F.iffH)
theorem D.imp (h : D E P) (k : D E Q) : D E (fun x => P x → Q x) :=
  h.combine k Formula.imp (fun x y => x → y) (fun _ _ _ => Iff.rfl)
theorem D.not (h : D E P) : D E (fun x => ¬ P x) := by
  obtain ⟨p,s,hs,hp⟩ := h
  exact ⟨F.neg p,s,hs,fun x => not_congr (hp x)⟩

theorem lower {s : α × M.obj → Nat → M.obj}
    (hs : ∀ i, E.plus.V (fun x => s x i)) :
    ∃ t : α → Nat → M.obj, (∀ i, E.V (fun x => t x i)) ∧
      ∃ r : Nat → Nat, ∀ x y i, push y (t x) (r i) = s (x,y) i := by
  have h (i) : ∃ p : Bool × (α → M.obj), E.V p.2 ∧
      ∀ x y, (if p.1 then y else p.2 x) = s (x,y) i := by
    rcases hs i with e|⟨g,h,e⟩
    · exact ⟨(true,fun _ => M.empty),E.constant _,fun x y => (congrFun e (x,y)).symm⟩
    exact ⟨(false,g),h,fun x y => (congrFun e (x,y)).symm⟩
  have w := Classical.axiomOfChoice h
  obtain ⟨f,hf⟩ := w
  refine ⟨fun x i => (f i).2 x,fun i => (hf i).1,fun i => if (f i).1 then 0 else i+1,?_⟩
  intro x y i
  have e := (hf i).2 x y
  dsimp only
  by_cases h' : (f i).1 = true
  · simp only [h',ite_true,push] at e ⊢;exact e
  simp only [h',push] at e ⊢; exact e

theorem D.all {R : α → M.obj → Prop} (h : D E.plus (fun x => R x.1 x.2)) :
    D E (fun x => ∀ y, R x y) := by
  obtain ⟨p,s,hs,hp⟩ := h
  obtain ⟨t,ht,r,hr⟩ := lower hs
  exact ⟨.all (F.ren r p),t,ht,fun x => forall_congr' fun y =>
    (F.renH p (hr x y)).trans (hp (x,y))⟩

theorem D.ex {R : α → M.obj → Prop} (h : D E.plus (fun x => R x.1 x.2)) :
    D E (fun x => ∃ y, R x y) := by
  obtain ⟨p,s,hs,hp⟩ := h
  obtain ⟨t,ht,r,hr⟩ := lower hs
  exact ⟨F.ex (F.ren r p),t,ht,fun x => F.exH.trans (exists_congr fun y =>
    (F.renH p (hr x y)).trans (hp (x,y)))⟩

theorem D.unary {R : M.obj → Prop} (d : D (Context.base M) R) : DefPred M R := by
  obtain ⟨p,s,hs,hp⟩ := d
  have h (i : Nat) : ∃ j, ∀ x, push x (s M.empty) j = s x i := by
    rcases hs i with e|⟨t,e⟩
    · exact ⟨0,fun x => (congrFun e x).symm⟩
    exact ⟨i+1,fun x => (congrFun e M.empty).trans (congrFun e x).symm⟩
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice h
  exact ⟨F.ren r p,s M.empty,fun x => (F.renH p (fun i => hr i x)).trans (hp x)⟩

theorem D.binary {R : M.obj → M.obj → Prop}
    (d : D (Context.base M).plus (fun x => R x.1 x.2)) : DefRel M R := by
  obtain ⟨p,s,hs,hp⟩ := d
  obtain ⟨t,ht,u,hu⟩ := lower hs
  have h (i : Nat) : ∃ j, ∀ x, push x (t M.empty) j = t x i := by
    rcases ht i with e|⟨y,e⟩
    · exact ⟨0,fun x => (congrFun e x).symm⟩
    exact ⟨i+1,fun x => (congrFun e M.empty).trans (congrFun e x).symm⟩
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice h
  refine ⟨F.ren (F.liftRen r) (F.ren u p),t M.empty,fun x y => ?_⟩
  refine (F.renH _ ?_).trans ((F.renH p (hu x y)).trans (hp (x,y)))
  rintro (_|i)
  · rfl
  exact hr i x

def A1 (f : M.obj → Prop) := ∀ {α : Type u} {E : Context M α} {a : α → M.obj},
  E.V a → D E (fun x => f (a x))
def A2 (f : M.obj → M.obj → Prop) :=
  ∀ {α : Type u} {E : Context M α} {a b : α → M.obj},
    E.V a → E.V b → D E (fun x => f (a x) (b x))

theorem one {R : M.obj → Prop} (d : DefPred M R) (ha : E.V a) :
    D E (fun x => R (a x)) := by
  obtain ⟨p,s,h⟩ := d
  refine ⟨p,fun x => push (a x) s,?_,fun x => h (a x)⟩
  rintro (_|i)
  · exact ha
  exact E.constant _

theorem two {R : M.obj → M.obj → Prop} (d : DefRel M R) (ha : E.V a) (hb : E.V b) :
    D E (fun x => R (a x) (b x)) := by
  obtain ⟨p,s,h⟩ := d
  refine ⟨p,fun x => push (b x) (push (a x) s),?_,fun x => h (a x) (b x)⟩
  rintro (_|_|i)
  · exact hb
  · exact ha
  exact E.constant _

end IU611.L
