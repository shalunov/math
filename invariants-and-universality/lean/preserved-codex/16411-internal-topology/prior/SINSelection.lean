import FixedCardinalConsistency
import TraceClosureProof

/-!
Internal maps for §16.4.11. Work in the owner's possibly nonstandard model.
Use its membership formula syntax, separation, replacement and well-ordering
to choose the coordinate maps and form their diagonal internally.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

universe u
namespace IU16411
open IU16410
variable {M : ZFCModel.{u}}

abbrev Env (M : ZFCModel.{u}) := Nat → M.obj
abbrev Context (M : ZFCModel.{u}) (α : Type u) := α → Env M

variable {α : Type u} {e : Context M α}

/-- A variable in a context of parameters and bound variables. -/
def Var (e : Context M α) (x : α → M.obj) : Prop :=
  ∃ i, ∀ a, e a i = x a

def Definable (e : Context M α) (P : α → Prop) : Prop :=
  ∃ p : Formula, ∀ a, p.holds M.mem (e a) ↔ P a

def bindCtx (e : Context M α) : Context M (α × M.obj) :=
  fun a => push a.2 (e a.1)

theorem Var.last : Var (bindCtx e) (fun a => a.2) := ⟨0, fun _ => rfl⟩
theorem Var.prev {x : α × M.obj → M.obj}
    (he : ∀ a b, x (a, b) = x (a, M.empty))
    (h : Var e (fun a => x (a, M.empty))) : Var (bindCtx e) x := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i+1, fun a => (hi a.1).trans (he a.1 a.2).symm⟩

namespace Definable
variable {x y z : α → M.obj} {P Q : α → Prop}

theorem mem (hx : Var e x) (hy : Var e y) :
    Definable e (fun a => M.mem (x a) (y a)) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  exact ⟨.mem i j, fun a => by rw [Formula.holds, hi, hj]⟩

theorem eq (hx : Var e x) (hy : Var e y) :
    Definable e (fun a => x a = y a) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  exact ⟨.eq i j, fun a => by rw [Formula.holds, hi, hj]⟩

theorem entry (hx : Var e x) (hy : Var e y) (hz : Var e z) :
    Definable e (fun a => M.atPair (x a) (y a) (z a)) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  obtain ⟨k, hk⟩ := hz
  exact ⟨.entry i j k, fun a => by rw [Formula.entry_spec (M := M), hi, hj, hk]⟩

theorem ordered (hx : Var e x) (hy : Var e y) (hz : Var e z) :
    Definable e (fun a => x a = M.ordered (y a) (z a)) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  obtain ⟨k, hk⟩ := hz
  exact ⟨.orderedAt i j k, fun a => by rw [Formula.ordered_spec (M := M), hi, hj, hk]⟩

theorem conj (hp : Definable e P) (hq : Definable e Q) :
    Definable e (fun a => P a ∧ Q a) := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hq
  exact ⟨p.conj q, fun a => by rw [Formula.conj_spec (M := M), hp, hq]⟩

theorem imp (hp : Definable e P) (hq : Definable e Q) :
    Definable e (fun a => P a → Q a) := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hq
  exact ⟨p.imp q, fun a => by rw [Formula.holds, hp, hq]⟩

theorem all {R : α → M.obj → Prop}
    (hr : Definable (bindCtx e) (fun a => R a.1 a.2)) :
    Definable e (fun a => ∀ x, R a x) := by
  obtain ⟨p,hp⟩ := hr
  exact ⟨p.all, fun a => forall_congr' (fun x => hp (a,x))⟩

theorem ex {R : α → M.obj → Prop}
    (hr : Definable (bindCtx e) (fun a => R a.1 a.2)) :
    Definable e (fun a => ∃ x, R a x) := by
  obtain ⟨p,hp⟩ := hr
  exact ⟨p.ex, fun a => (Formula.ex_spec (M := M) _ _).trans
    (exists_congr (fun x => hp (a,x)))⟩
end Definable

/-- Relational presentation of Map, without an application function symbol. -/
def Graph (M : ZFCModel.{u}) (f A B : M.obj) : Prop :=
  (∀ z, M.mem z f → ∃ x y, M.mem x A ∧ M.mem y B ∧ z = M.ordered x y) ∧
  ∀ x, M.mem x A → ∃ y, M.mem y B ∧ M.atPair f x y ∧ ∀ z, M.atPair f x z → z = y

theorem graph_def {f A B : α → M.obj} (hf : Var e f) (ha : Var e A) (hb : Var e B) :
    Definable e (fun a => Graph M (f a) (A a) (B a)) := by
  unfold Graph
  repeat' first | assumption | apply Definable.conj | apply Definable.all | apply Definable.ex | apply Definable.imp | apply Definable.entry | apply Definable.ordered | apply Definable.mem | apply Definable.eq | apply Var.last | (apply Var.prev; · intros; rfl)

theorem value {A B f x y : M.obj} (h : M.Map f A B) (p : M.atPair f x y) :
    y = M.app f x := by
  obtain ⟨z, _, eq⟩ := h.1 _ p
  obtain ⟨rfl, r⟩ := ordered_inj (M := M) eq
  exact r

theorem graph_iff {A B f : M.obj} : Graph M f A B ↔ M.Map f A B := by
  constructor
  · intro h
    have total (x) (hx : M.mem x A) :
        M.mem (M.app f x) B ∧ M.atPair f x (M.app f x) ∧
          ∀ z, M.atPair f x z → z = M.app f x := by
      obtain ⟨y, hy, hp, hu⟩ := h.2 x hx
      rw [M.laws.application f x y hp hu]
      exact ⟨hy, hp, hu⟩
    refine ⟨?_, fun x hx => ⟨(total x hx).1, (total x hx).2.1⟩⟩
    intro z hz
    obtain ⟨x,y,hx,_,rfl⟩ := h.1 _ hz
    exact ⟨x, hx, by rw [(total x hx).2.2 y hz]⟩
  · intro h
    refine ⟨?_, fun x hx => ⟨_, (h.2 x hx).1, (h.2 x hx).2, fun _ => value h⟩⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := h.1 _ hz
    exact ⟨x, _, hx, (h.2 x hx).1, rfl⟩

def Described (M : ZFCModel.{u}) (R : M.obj → M.obj → Prop) : Prop :=
  ∃ s : Env M, ∀ {β : Type u} {d : Context M β} {i f : β → M.obj},
    (∀ n, Var d (fun _ => s n)) → Var d i → Var d f → Definable d (fun a => R (i a) (f a))

theorem Var.more {x : α → M.obj} (h : Var e x) :
    Var (bindCtx e) (fun a => x a.1) := Var.prev (fun _ _ => rfl) h

theorem Var.const (s : Env M) (i : Nat) :
    Var (fun _ : M.obj => s) (fun _ => s i) := ⟨i, fun _ => rfl⟩

theorem collect {A B : M.obj} {v : M.obj → M.obj} {R : M.obj → M.obj → Prop}
    (d : Described M R) (hb : ∀ x, M.mem x A → M.mem (v x) B)
    (spec : ∀ x, M.mem x A → ∀ y, R x y ↔ y = v x) :
    ∃ f, M.Map f A B ∧ ∀ x, M.mem x A → M.app f x = v x := by
  obtain ⟨s, hd⟩ := d
  let e₀ : Context M M.obj := fun _ => s
  have defn : Definable (bindCtx (bindCtx e₀))
      (fun a => ∃ y, a.2 = M.ordered a.1.2 y ∧ R a.1.2 y) := by
    apply Definable.ex
    exact Definable.conj (Definable.ordered Var.last.more Var.last.more.more Var.last)
      (hd (fun n => (Var.const s n).more.more.more) Var.last.more.more Var.last)
  obtain ⟨p, hp⟩ := defn
  have char (x) (hx : M.mem x A) (y) :
      p.holds M.mem (push y (push x s)) ↔ y = M.ordered x (v x) := by
    refine (hp ((M.empty, x), y)).trans ?_
    exact ⟨by rintro ⟨z, heq, hz⟩; rw [(spec x hx z).mp hz] at heq; exact heq,
      fun heq => ⟨v x, heq, (spec x hx _).mpr rfl⟩⟩
  obtain ⟨f,hf⟩ := M.laws.replacement p s A fun x hx =>
    ⟨_, (char x hx _).mpr rfl, fun _ => (char x hx _).mp⟩
  have eval (x) (hx : M.mem x A) : M.app f x = v x := by
    apply M.laws.application _ _ _ ((hf _).mpr ⟨x, hx, (char x hx _).mpr rfl⟩)
    intro z hz
    obtain ⟨a,ha,he⟩ := (hf _).mp hz
    obtain ⟨rfl,eq⟩ := ordered_inj (M := M) ((char a ha _).mp he)
    exact eq
  refine ⟨f, ⟨?_, ?_⟩, eval⟩
  · intro t ht
    obtain ⟨x,hx,he⟩ := (hf _).mp ht
    exact ⟨x,hx,by rw [eval x hx]; exact (char x hx t).mp he⟩
  · intro x hx
    rw [eval x hx]
    exact ⟨hb x hx, (hf _).mpr ⟨x,hx,(char x hx _).mpr rfl⟩⟩

def Least (M : ZFCModel.{u}) (R : M.obj → M.obj → Prop) (B u i f : M.obj) : Prop :=
  M.mem f B ∧ R i f ∧ ∀ g j k, M.mem g B → M.atPair u f j → M.atPair u g k →
    M.mem k j → R i g → g = f

theorem select {A B : M.obj} {R : M.obj → M.obj → Prop}
    (d : Described M R) (h : ∀ i, M.mem i A → ∃ f, M.mem f B ∧ R i f) :
    ∃ F, M.Map F A B ∧ ∀ i, M.mem i A → R i (M.app F i) := by
  classical
  obtain ⟨s, hd⟩ := d
  obtain ⟨b,ord,u,hu,inj,_⟩ := M.laws.choice B
  have least : Described M (Least M R B u) := by
    refine ⟨push B (push u s), ?_⟩
    intro β d i f hparams hi hf
    have hB : Var d (fun _ => B) := hparams 0
    have hu' : Var d (fun _ => u) := hparams 1
    have hs (n) : Var d (fun _ => s n) := hparams (n+2)
    unfold Least
    refine Definable.conj (Definable.mem hf hB) (Definable.conj (hd hs hi hf) ?_)
    apply Definable.all
    apply Definable.all
    apply Definable.all
    refine Definable.imp (Definable.mem Var.last.more.more hB.more.more.more) ?_
    refine Definable.imp (Definable.entry hu'.more.more.more hf.more.more.more Var.last.more) ?_
    refine Definable.imp (Definable.entry hu'.more.more.more Var.last.more.more Var.last) ?_
    refine Definable.imp (Definable.mem Var.last Var.last.more) ?_
    exact Definable.imp (hd (fun n => (hs n).more.more.more) hi.more.more.more Var.last.more.more)
      (Definable.eq Var.last.more.more hf.more.more.more)
  have existsLeast (i) (hi : M.mem i A) : ∃ f, Least M R B u i f := by
    let t := push B (push u (push i s))
    let e₀ : Context M M.obj := fun _ => t
    have hd' : Definable (bindCtx e₀) (fun a =>
        ∃ f, M.mem f B ∧ M.atPair u f a.2 ∧ R i f) := by
      apply Definable.ex
      refine Definable.conj (Definable.mem Var.last (Var.const t 0).more.more) ?_
      refine Definable.conj (Definable.entry (Var.const t 1).more.more Var.last Var.last.more) ?_
      exact hd (fun n => (Var.const t (n+3)).more.more) (Var.const t 2).more.more Var.last
    obtain ⟨p,hp⟩ := hd'
    obtain ⟨D,hD⟩ := M.laws.separation p t b
    have member (f) (hf : M.mem f B) (hr : R i f) : M.mem (M.app u f) D :=
      (hD _).mpr ⟨(hu.2 f hf).1, (hp (M.empty, _)).mpr ⟨f,hf,(hu.2 f hf).2,hr⟩⟩
    have hn : D ≠ M.empty := by
      obtain ⟨f,hf,hr⟩ := h i hi
      intro he
      exact M.laws.empty_spec _ (he ▸ member f hf hr)
    obtain ⟨j,hj,minimal⟩ := M.laws.foundation D hn
    obtain ⟨f,hf,he,hr⟩ := (hp (M.empty,j)).mp ((hD j).mp hj).2
    refine ⟨f,hf,hr,?_⟩
    intro g l k hg hl hk hkl hrg
    rw [value hu hk, value hu hl, ← value hu he] at hkl
    exact (minimal _ hkl (member g hg hrg)).elim
  have unique (i f g) (hf : Least M R B u i f) (hg : Least M R B u i g) : g = f := by
    obtain ⟨fj,fp⟩ := hu.2 f hf.1
    obtain ⟨gj,gp⟩ := hu.2 g hg.1
    rcases ord.2.2 _ _ gj fj with e | lt | gt
    · exact inj g f hg.1 hf.1 e
    · exact hf.2.2 g _ _ hg.1 fp gp lt hg.2.1
    · exact (hg.2.2 f _ _ hf.1 gp fp gt hf.2.1).symm
  let v := fun i => if h : M.mem i A then (existsLeast i h).choose else M.empty
  have hv (i) (hi : M.mem i A) : Least M R B u i (v i) := by
    simp only [v, dite_eq_left hi]
    exact (existsLeast i hi).choose_spec
  obtain ⟨F,hF,eval⟩ := collect least (fun i hi => (hv i hi).1)
    (fun i hi f => ⟨unique i _ f (hv i hi), fun eq => eq.symm ▸ hv i hi⟩)
  exact ⟨F,hF,fun i hi => by rw [eval i hi]; exact (hv i hi).2.1⟩

theorem closed (G : GroupCode M) {x y : M.obj} (hx : M.mem x G.carrier)
    (hy : M.mem y G.carrier) : M.mem (G.prod x y) G.carrier := by
  obtain ⟨D,hD,hm⟩ := G.binary
  exact (hm.2 _ ((hD _).mpr ⟨x,y,hx,hy,rfl⟩)).1

theorem compose {G H L : GroupCode M} {f g : M.obj} (hf : Hom G H f) (hg : Hom H L g) :
    ∃ r, Hom G L r ∧ ∀ x, M.mem x G.carrier → M.app r x = M.app g (M.app f x) := by
  let R := fun x z => ∃ y, M.atPair f x y ∧ M.atPair g y z
  have d : Described M R := by
    refine ⟨push f (fun _ => g), ?_⟩
    intro β e x z h hx hz
    apply Definable.ex
    exact Definable.conj (Definable.entry (h 0).more hx.more Var.last)
      (Definable.entry (h 1).more Var.last hz.more)
  have spec (x) (hx : M.mem x G.carrier) (z) : R x z ↔ z = M.app g (M.app f x) := by
    constructor
    · rintro ⟨y,hy,hz⟩
      rw [value hf.1 hy] at hz
      exact value hg.1 hz
    · rintro rfl
      exact ⟨_, (hf.1.2 x hx).2, (hg.1.2 _ (hf.1.2 x hx).1).2⟩
  obtain ⟨r,hr,ev⟩ := collect d (fun x hx => (hg.1.2 _ (hf.1.2 x hx).1).1) spec
  refine ⟨r, ⟨hr, ?_, ?_⟩, ev⟩
  · rw [ev _ G.unit_mem, hf.2.1, hg.2.1]
  · intro x y hx hy
    rw [ev _ (closed G hx hy), hf.2.2 x y hx hy, hg.2.2 _ _ (hf.1.2 _ hx).1 (hf.1.2 _ hy).1,
      ev x hx, ev y hy]

def ContinuousOn (M : ZFCModel.{u}) (A s t f : M.obj) : Prop :=
  ∀ V, M.mem V t → ∀ x, M.mem x A → M.mem (M.app f x) V →
    ∃ U, M.mem U s ∧ M.mem x U ∧ ∀ y, M.mem y U → M.mem (M.app f y) V

def Section (M : ZFCModel.{u}) (R i U : M.obj) : Prop :=
  ∀ x, M.mem x U ↔ M.atPair R x i

def Good (G H : GroupCode M) (s t R i f : M.obj) : Prop :=
  Hom G H f ∧ ContinuousOn M G.carrier s t f ∧
    ∀ U, M.mem U s → M.mem G.id U → Section M R i U →
      ∃ V, M.mem V t ∧ M.mem H.id V ∧ ∀ y, M.mem y G.carrier → M.mem (M.app f y) V → M.mem y U

def Mult (M : ZFCModel.{u}) (m x y z : M.obj) : Prop :=
  ∃ p, p = M.ordered x y ∧ M.atPair m p z

theorem mult_def {m x y z : α → M.obj} (hm : Var e m) (hx : Var e x)
    (hy : Var e y) (hz : Var e z) :
    Definable e (fun a => Mult M (m a) (x a) (y a) (z a)) := by
  unfold Mult
  apply Definable.ex
  exact Definable.conj (Definable.ordered Var.last hx.more hy.more)
    (Definable.entry hm.more Var.last hz.more)

theorem mult (G : GroupCode M) {x y z : M.obj} (hx : M.mem x G.carrier)
    (hy : M.mem y G.carrier) : Mult M G.mul x y z ↔ z = G.prod x y := by
  obtain ⟨D,hD,hm⟩ := G.binary
  exact ⟨by rintro ⟨p,rfl,h⟩; exact value hm h,
    by rintro rfl; exact ⟨_,rfl,(hm.2 _ ((hD _).mpr ⟨x,y,hx,hy,rfl⟩)).2⟩⟩

def Respects (M : ZFCModel.{u}) (A m n f : M.obj) : Prop :=
  ∀ x y z a b, M.mem x A → M.mem y A → Mult M m x y z →
    M.atPair f x a → M.atPair f y b → ∃ c, M.atPair f z c ∧ Mult M n a b c

set_option maxHeartbeats 1200000 in
theorem respects_def {A m n f : α → M.obj} (hA : Var e A) (hm : Var e m)
    (hn : Var e n) (hf : Var e f) :
    Definable e (fun a => Respects M (A a) (m a) (n a) (f a)) := by
  unfold Respects
  repeat' first | assumption | apply mult_def | apply Definable.conj | apply Definable.all | apply Definable.ex
                | apply Definable.imp | apply Definable.entry | apply Definable.mem
                | apply Var.last | (apply Var.prev; · intros; rfl)

theorem hom_iff {G H : GroupCode M} {f : M.obj} :
    Hom G H f ↔ Graph M f G.carrier H.carrier ∧ M.atPair f G.id H.id ∧
      Respects M G.carrier G.mul H.mul f := by
  rw [graph_iff]
  constructor
  · rintro ⟨hf, hid, hm⟩
    refine ⟨hf, hid ▸ (hf.2 _ G.unit_mem).2, ?_⟩
    intro x y z a b hx hy hz ha hb
    rw [(mult G hx hy).mp hz, value hf ha, value hf hb]
    refine ⟨_,(hf.2 _ (closed G hx hy)).2,?_⟩
    exact (mult H (hf.2 _ hx).1 (hf.2 _ hy).1).mpr (hm x y hx hy)
  · rintro ⟨hf, hid, hm⟩
    refine ⟨hf, (value hf hid).symm, ?_⟩
    intro x y hx hy
    obtain ⟨c,hc,h⟩ := hm x y _ _ _ hx hy ((mult G hx hy).mpr rfl) (hf.2 _ hx).2 (hf.2 _ hy).2
    exact (value hf hc).symm.trans ((mult H (hf.2 _ hx).1 (hf.2 _ hy).1).mp h)

def Visits (M : ZFCModel.{u}) (f x V : M.obj) := ∃ a, M.atPair f x a ∧ M.mem a V

theorem visit_def {f x V : α → M.obj} (hf : Var e f) (hx : Var e x) (hV : Var e V) :
    Definable e (fun a => Visits M (f a) (x a) (V a)) := by
  unfold Visits
  apply Definable.ex
  exact Definable.conj (Definable.entry hf.more hx.more Var.last) (Definable.mem Var.last hV.more)

theorem visits {f A B x V : M.obj} (hf : M.Map f A B) (hx : M.mem x A) :
    Visits M f x V ↔ M.mem (M.app f x) V :=
  ⟨by rintro ⟨a,ha,h⟩; rw [value hf ha] at h; exact h, fun h => ⟨_, (hf.2 _ hx).2,h⟩⟩

theorem Definable.iff {P Q : α → Prop} (hp : Definable e P) (hq : Definable e Q) :
    Definable e (fun a => P a ↔ Q a) := by
  obtain ⟨p,h⟩ := (hp.imp hq).conj (hq.imp hp)
  exact ⟨p, fun a => (h a).trans iff_iff_implies_and_implies.symm⟩

def Pulls (M : ZFCModel.{u}) (A s t f : M.obj) : Prop :=
  ∀ V, M.mem V t → ∀ x, M.mem x A → Visits M f x V →
    ∃ U, M.mem U s ∧ M.mem x U ∧ ∀ y, M.mem y U → Visits M f y V

def Shrinks (M : ZFCModel.{u}) (A g h s t R i f : M.obj) : Prop :=
  ∀ U, M.mem U s → M.mem g U → (∀ x, M.mem x U ↔ M.atPair R x i) →
    ∃ V, M.mem V t ∧ M.mem h V ∧ ∀ y, M.mem y A → Visits M f y V → M.mem y U

set_option maxHeartbeats 1200000 in
theorem pulls_def {A s t f : α → M.obj} (hA : Var e A) (hs : Var e s)
    (ht : Var e t) (hf : Var e f) :
    Definable e (fun a => Pulls M (A a) (s a) (t a) (f a)) := by
  unfold Pulls
  repeat' first | assumption | apply visit_def | apply Definable.conj | apply Definable.all | apply Definable.ex
                | apply Definable.imp | apply Definable.mem
                | apply Var.last | (apply Var.prev; · intros; rfl)

set_option maxHeartbeats 1200000 in
theorem shrinks_def {A g h s t R i f : α → M.obj} (hA : Var e A) (hg : Var e g) (hh : Var e h)
    (hs : Var e s) (ht : Var e t) (hr : Var e R) (hi : Var e i) (hf : Var e f) :
    Definable e (fun a => Shrinks M (A a) (g a) (h a) (s a) (t a) (R a) (i a) (f a)) := by
  unfold Shrinks
  repeat' first | assumption | apply visit_def | apply Definable.conj | apply Definable.all | apply Definable.ex
                | apply Definable.imp | apply Definable.iff | apply Definable.entry
                | apply Definable.mem | apply Var.last | (apply Var.prev; · intros; rfl)

theorem good_def {G H : GroupCode M} {s : M.obj} (hs : GroupTopology G s)
    (t R : M.obj) : Described M (Good G H s t R) := by
  refine ⟨push G.carrier (push H.carrier (push G.id (push H.id (push G.mul
    (push H.mul (push s (push t (fun _ => R)))))))), ?_⟩
  intro β d i f h hi hf
  have form := ((graph_def hf (h 0) (h 1)).conj
    ((Definable.entry hf (h 2) (h 3)).conj (respects_def (h 0) (h 4) (h 5) hf))).conj
      ((pulls_def (h 0) (h 6) (h 7) hf).conj
        (shrinks_def (h 0) (h 2) (h 3) (h 6) (h 7) (h 8) hi hf))
  obtain ⟨p,hp⟩ := form
  refine ⟨p,fun a => (hp a).trans ?_⟩
  change ((Graph M (f a) G.carrier H.carrier ∧ M.atPair (f a) G.id H.id ∧
    Respects M G.carrier G.mul H.mul (f a)) ∧ Pulls M G.carrier s t (f a) ∧
    Shrinks M G.carrier G.id H.id s t R (i a) (f a)) ↔ Good G H s t R (i a) (f a)
  rw [← hom_iff]
  constructor
  · rintro ⟨hm,hc,hr⟩
    refine ⟨hm, ?_, ?_⟩
    · intro V hv x hx h
      obtain ⟨U,hu,hxU,k⟩ := hc V hv x hx ((visits hm.1 hx).mpr h)
      exact ⟨U,hu,hxU,fun y hy => (visits hm.1 (hs.subsets U hu y hy)).mp (k y hy)⟩
    · intro U hu hx he
      obtain ⟨V,hv,hi,k⟩ := hr U hu hx he
      exact ⟨V,hv,hi,fun y hy h => k y hy ((visits hm.1 hy).mpr h)⟩
  · rintro ⟨hm,hc,hr⟩
    refine ⟨hm, ?_, ?_⟩
    · intro V hv x hx h
      obtain ⟨U,hu,hxU,k⟩ := hc V hv x hx ((visits hm.1 hx).mp h)
      exact ⟨U,hu,hxU,fun y hy => (visits hm.1 (hs.subsets U hu y hy)).mpr (k y hy)⟩
    · intro U hu hx he
      obtain ⟨V,hv,hi,k⟩ := hr U hu hx he
      exact ⟨V,hv,hi,fun y hy h => k y hy ((visits hm.1 hy).mp h)⟩

theorem ext {A B f g : M.obj} (hf : M.Map f A B) (hg : M.Map g A B)
    (h : ∀ i, M.mem i A → M.app f i = M.app g i) : f = g := by
  apply M.laws.ext
  intro z
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := hf.1 z hz
    rw [h i hi]
    exact (hg.2 i hi).2
  · intro hz
    obtain ⟨i,hi,rfl⟩ := hg.1 z hz
    rw [← h i hi]
    exact (hf.2 i hi).2

/-- Two applications of first-order replacement, one for the rows and one
for the full diagonal map. Neither graph is an externally chosen family. -/
theorem transpose {I A B C D F : M.obj} (hF : M.Map F I C)
    (hf : ∀ i, M.mem i I → M.Map (M.app F i) A B)
    (hD : ∀ f, M.mem f D ↔ M.Map f I B) :
    ∃ r, M.Map r A D ∧ ∀ x, M.mem x A → ∀ i, M.mem i I →
      M.app (M.app r x) i = M.app (M.app F i) x := by
  classical
  let R := fun x i z => ∃ f, M.atPair F i f ∧ M.atPair f x z
  have spec (x) (hx : M.mem x A) (i) (hi : M.mem i I) (z) :
      R x i z ↔ z = M.app (M.app F i) x := by
    constructor
    · rintro ⟨f,hf',hz⟩
      rw [value hF hf'] at hz
      exact value (hf i hi) hz
    · rintro rfl
      exact ⟨_,(hF.2 i hi).2,((hf i hi).2 x hx).2⟩
  have row (x) (hx : M.mem x A) :
      ∃ y, M.Map y I B ∧ ∀ i, M.mem i I → M.app y i = M.app (M.app F i) x := by
    have d : Described M (R x) := by
      refine ⟨push F (fun _ => x), ?_⟩
      intro β e i z h hi hz
      apply Definable.ex
      exact Definable.conj (Definable.entry (h 0).more hi.more Var.last)
        (Definable.entry Var.last (h 1).more hz.more)
    exact collect d (fun i hi => ((hf i hi).2 x hx).1) (spec x hx)
  let v := fun x => if h : M.mem x A then (row x h).choose else M.empty
  have hv (x) (hx : M.mem x A) :
      M.Map (v x) I B ∧ ∀ i, M.mem i I → M.app (v x) i = M.app (M.app F i) x := by
    simp only [v, dite_eq_left hx]
    exact (row x hx).choose_spec
  let T := fun x y => Graph M y I B ∧
    ∀ i, M.mem i I → ∃ z, M.atPair y i z ∧ R x i z
  have dT : Described M T := by
    refine ⟨push I (push B (fun _ => F)), ?_⟩
    intro β e x y h hx hy
    refine Definable.conj (graph_def hy (h 0) (h 1)) ?_
    apply Definable.all
    refine Definable.imp (Definable.mem Var.last (h 0).more) ?_
    apply Definable.ex
    refine Definable.conj (Definable.entry hy.more.more Var.last.more Var.last) ?_
    apply Definable.ex
    exact Definable.conj (Definable.entry (h 2).more.more.more Var.last.more.more Var.last)
      (Definable.entry Var.last hx.more.more.more Var.last.more)
  have key (x) (hx : M.mem x A) (y) : T x y ↔ y = v x := by
    constructor
    · rintro ⟨hy,k⟩
      apply ext (graph_iff.mp hy) (hv x hx).1
      intro i hi
      obtain ⟨z,hz,h⟩ := k i hi
      rw [← value (graph_iff.mp hy) hz, (spec x hx i hi z).mp h, (hv x hx).2 i hi]
    · rintro rfl
      exact ⟨graph_iff.mpr (hv x hx).1, fun i hi =>
        ⟨_,((hv x hx).1.2 i hi).2, (spec x hx i hi _).mpr ((hv x hx).2 i hi)⟩⟩
  obtain ⟨r,hr,ev⟩ := collect dT (fun x hx => (hD _).mpr (hv x hx).1) key
  exact ⟨r,hr,fun x hx => by rw [ev x hx]; exact (hv x hx).2⟩

theorem maps_bounded (M : ZFCModel.{u}) (A B : M.obj) :
    ∃ C, ∀ f, M.Map f A B → M.mem f C := by
  let D := M.sUnion (M.pair A B)
  have pair {x y} (hx : M.mem x D) (hy : M.mem y D) : M.mem (M.pair x y) (M.power D) := by
    apply (M.laws.power_spec _ _).mpr
    intro z hz
    rcases (M.laws.pair_spec _ _ _).mp hz with rfl | rfl
    · exact hx
    · exact hy
  refine ⟨M.power (M.power (M.power D)), ?_⟩
  intro f hf
  apply (M.laws.power_spec _ _).mpr
  intro p hp
  obtain ⟨x,hx,rfl⟩ := hf.1 _ hp
  have h1 : M.mem x D := (M.laws.union_spec _ _).mpr ⟨A,(M.laws.pair_spec _ _ _).mpr (.inl rfl),hx⟩
  have h2 : M.mem (M.app f x) D :=
    (M.laws.union_spec _ _).mpr ⟨B,(M.laws.pair_spec _ _ _).mpr (.inr rfl),(hf.2 _ hx).1⟩
  apply (M.laws.power_spec _ _).mpr
  intro z hz
  rcases (M.laws.pair_spec _ _ _).mp hz with rfl | rfl
  · exact pair h1 h1
  · exact pair h1 h2

end IU16411
