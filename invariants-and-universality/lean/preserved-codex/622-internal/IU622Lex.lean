import IU622Last
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000
open IU16410
universe u
namespace IU622
variable {M : Sets.{u}} {A : Type u}

variable {e : Env M A} {a : A → M.obj}

theorem V.ordinal (h : V e a) : D e (fun v => M.Ordinal (a v)) := by
  unfold Sets.Ordinal
  apply D.and h.transitive
  apply D.and
  · apply D.all
    exact ((last e).mem h.up).imp (last e).transitive
  · apply D.all
    apply D.all
    have x := (last e).up
    have y := last e.up
    exact (x.mem h.up.up).imp ((y.mem h.up.up).imp ((x.eq y).or ((x.mem y).or (y.mem x))))

/-- Induction is only used for separation instances in the original language. -/
theorem nat_ind (Z : ZF M) (s : Nat → M.obj) (p : M.obj → Prop)
    (d : D (M:=M) ⟨fun x => push x s⟩ p) (z : p M.empty)
    (step : ∀ k, M.mem k M.omega → p k → p (M.succ k)) :
    ∀ k, M.mem k M.omega → p k := by
  obtain ⟨b,hb⟩ := separate Z s M.omega _ d
  have I : M.inductiveSet b := by
    refine ⟨(hb _).mpr ⟨Z.infinity.1.1,z⟩,?_⟩
    intro k h
    obtain ⟨hk,ih⟩ := (hb _).mp h
    exact (hb _).mpr ⟨Z.infinity.1.2 _ hk,step _ hk ih⟩
  exact fun k h => ((hb _).mp (Z.infinity.2 b I k h)).2

theorem mem_succ (Z : ZF M) (a b : M.obj) :
    M.mem a (M.succ b) ↔ M.mem a b ∨ a = b := by
  constructor
  · intro h
    obtain ⟨c,hc,k⟩ := (Z.union _ _).mp h
    rcases (Z.pair _ _ _).mp hc with rfl|rfl
    · exact .inl k
    · exact .inr (((Z.pair _ _ _).mp k).elim id id)
  · rintro (h|rfl)
    · exact (Z.union _ _).mpr ⟨_,(Z.pair _ _ _).mpr (.inl rfl),h⟩
    · exact (Z.union _ _).mpr ⟨_,(Z.pair _ _ _).mpr (.inr rfl),(Z.pair _ _ _).mpr (.inl rfl)⟩

theorem nat_sub (Z : ZF M) : M.isTrans M.omega := by
  let s : Nat → M.obj := fun _ => M.omega
  apply nat_ind Z s (fun k => M.sub k M.omega)
  · exact V.sub ⟨0,fun _ => rfl⟩ ⟨1,fun _ => rfl⟩
  · exact fun _ h => (Z.empty _ h).elim
  · intro k hk ih x hx
    rcases (mem_succ Z _ _).mp hx with h|rfl
    · exact ih x h
    · exact hk

theorem nat_ord (Z : ZF M) : ∀ n, M.mem n M.omega → M.Ordinal n := by
  apply nat_ind Z (fun _ => M.empty) M.Ordinal
  · exact V.ordinal ⟨0,fun _ => rfl⟩
  · exact ⟨fun _ h => (Z.empty _ h).elim,fun _ h => (Z.empty _ h).elim,
      fun _ _ h => (Z.empty _ h).elim⟩
  · intro k _ ih
    refine ⟨?_,?_,?_⟩
    · intro x hx y hy
      apply (mem_succ Z _ _).mpr
      rcases (mem_succ Z _ _).mp hx with h|rfl
      · exact .inl (ih.1 _ h _ hy)
      · exact .inl hy
    · intro x hx
      rcases (mem_succ Z _ _).mp hx with h|rfl
      · exact ih.2.1 _ h
      · exact ih.1
    · intro x y hx hy
      rcases (mem_succ Z _ _).mp hx with h|rfl <;>
        rcases (mem_succ Z _ _).mp hy with g|rfl
      · exact ih.2.2 _ _ h g
      · exact .inr (.inl h)
      · exact .inr (.inr g)
      · exact .inl rfl

theorem not_mem_self (Z : ZF M) (x : M.obj) : ¬ M.mem x x := by
  have h : M.mem x (M.pair x x) := (Z.pair _ _ _).mpr (.inl rfl)
  obtain ⟨y,hy,g⟩ := Z.foundation (M.pair x x) (fun e => Z.empty _ (e ▸ h))
  have e := ((Z.pair _ _ _).mp hy).elim id id
  subst y
  exact fun k => g _ k h

/-- Any nonempty definable subclass of an internal set has a membership
minimum in the foundation sense. The predicate is not an arbitrary
external subclass of the model. -/
theorem least (Z : ZF M) (s : Nat → M.obj) (b : M.obj) (p : M.obj → Prop)
    (d : D (M:=M) ⟨fun x => push x s⟩ p)
    (ne : ∃ x, M.mem x b ∧ p x) :
    ∃ x, M.mem x b ∧ p x ∧ ∀ y, M.mem y b → p y → ¬ M.mem y x := by
  obtain ⟨a,ha⟩ := separate Z s b _ d
  obtain ⟨x,hx⟩ := ne
  obtain ⟨z,hz,H⟩ := Z.foundation a (fun e => Z.empty _ (e ▸ (ha _).mpr hx))
  exact ⟨z,((ha _).mp hz).1,((ha _).mp hz).2,fun y hy p' k => H y k ((ha _).mpr ⟨hy,p'⟩)⟩

/-- Initial-segment comparison of internal function graphs. -/
def Agree (M : Sets) (f g n : M.obj) : Prop :=
  ∀ j, M.mem j n → ∀ x, M.atPair f j x ↔ M.atPair g j x

def Before (M : Sets) (n g f : M.obj) : Prop :=
  ∃ j, M.mem j n ∧ Agree M g f j ∧
    ∃ x y, M.atPair g j x ∧ M.atPair f j y ∧ M.mem x y

def LeastPrefix (M : Sets) (S n : M.obj) : Prop :=
  ∃ f, M.mem f S ∧ ∀ g, M.mem g S → ¬ Before M n g f

variable {f g n : A → M.obj}
theorem V.agree (Z : ZF M) (hf : V e f) (hg : V e g) (hn : V e n) :
    D e (fun t => Agree M (f t) (g t) (n t)) := by
  unfold Agree
  apply D.all
  apply D.imp ((last e).mem hn.up)
  apply D.all
  exact (V.atPair Z hf.up.up (last e).up (last e.up)).iff
    (V.atPair Z hg.up.up (last e).up (last e.up))

theorem V.before (Z : ZF M) (hn : V e n) (hg : V e g) (hf : V e f) :
    D e (fun t => Before M (n t) (g t) (f t)) := by
  unfold Before
  apply D.ex
  apply D.and ((last e).mem hn.up)
  apply D.and (V.agree Z hg.up hf.up (last e))
  apply D.ex
  apply D.ex
  apply D.and (V.atPair Z hg.up.up.up (last e).up.up (last e.up).up)
  exact (V.atPair Z hf.up.up.up (last e).up.up (last e.up.up)).and
    ((last e.up).up.mem (last e.up.up))

theorem V.leastPrefix (Z : ZF M) (hS : V e f) (hn : V e n) :
    D e (fun t => LeastPrefix M (f t) (n t)) := by
  unfold LeastPrefix
  apply D.ex
  apply D.and ((last e).mem hS.up)
  apply D.all
  exact ((last e.up).mem hS.up.up).imp (V.before Z hn.up.up (last e.up) (last e).up).neg

theorem lex_least (Z : ZF M) {S n b : M.obj} (hn : M.mem n M.omega)
    (family : ∀ f, M.mem f S → M.Map f n b) (ne : ∃ f, M.mem f S) :
    LeastPrefix M S n := by
  let s := push S (fun _ => n)
  let e : Env M M.obj := ⟨fun x => push x s⟩
  have hS : V e (fun _ => S) := ⟨1,fun _ => rfl⟩
  have hN : V e (fun _ => n) := ⟨2,fun _ => rfl⟩
  have X : V e id := ⟨0,fun _ => rfl⟩
  have p : ∀ i, M.mem i M.omega → M.sub i n → LeastPrefix M S i := by
    apply nat_ind Z s (fun i => M.sub i n → LeastPrefix M S i)
    · exact (X.sub hN).imp (V.leastPrefix Z hS X)
    · obtain ⟨f,hf⟩ := ne
      exact fun _ => ⟨f,hf,fun _ _ ⟨j,hj,_⟩ => Z.empty j hj⟩
    · intro k _ ih sub
      have hk := sub k ((mem_succ Z _ _).mpr (.inr rfl))
      have H := (nat_ord Z n hn).1 _ hk
      obtain ⟨f,hf,minf⟩ := ih H
      let t := push S (push f (fun _ => k))
      let d : Env M M.obj := ⟨fun x => push x t⟩
      have vs : V d (fun _ => S) := ⟨1,fun _ => rfl⟩
      have vf : V d (fun _ => f) := ⟨2,fun _ => rfl⟩
      have vk : V d (fun _ => k) := ⟨3,fun _ => rfl⟩
      have vx : V d id := ⟨0,fun _ => rfl⟩
      let q := fun y => ∃ g, M.mem g S ∧ Agree M g f k ∧ M.atPair g k y
      have dq : D d q := by
        unfold q
        apply D.ex
        exact ((last d).mem vs.up).and ((V.agree Z (last d) vf.up vk.up).and
          (V.atPair Z (last d) vk.up vx.up))
      have hf' := (family f hf).2 _ hk
      obtain ⟨y,_,⟨g,hg,eq,gy⟩,miny⟩ := least Z t b q dq
        ⟨_,hf'.1,f,hf,fun _ _ _ => Iff.rfl,hf'.2⟩
      refine ⟨g,hg,?_⟩
      rintro l hl ⟨j,hj,agree,x,z,lx,gz,lt⟩
      rcases (mem_succ Z _ _).mp hj with hj'|rfl
      · exact minf l hl ⟨j,hj',fun i hi a =>
          (agree i hi a).trans (eq i ((nat_ord Z _ (nat_sub Z _ hn k hk)).1 _ hj' _ hi) a),
          x,z,lx,(eq j hj' z).mp gz,lt⟩
      · have yz := (value Z (family g hg) gy).2.trans (value Z (family g hg) gz).2.symm
        subst z
        have xb := ((family l hl).2 _ hk).1
        rw [← (value Z (family l hl) lx).2] at xb
        exact miny x xb ⟨l,hl,fun i hi a => (agree i hi a).trans (eq i hi a),lx⟩ lt
  exact p _ hn (fun _ h => h)

theorem lex_total (Z : ZF M) {n b f g : M.obj} (hb : M.Ordinal b)
    (hf : M.Map f n b) (hg : M.Map g n b) :
    f = g ∨ Before M n f g ∨ Before M n g f := by
  let s := push f (fun _ => g)
  let e : Env M M.obj := ⟨fun x => push x s⟩
  have F : V e (fun _ => f) := ⟨1,fun _ => rfl⟩
  have G : V e (fun _ => g) := ⟨2,fun _ => rfl⟩
  have X : V e id := ⟨0,fun _ => rfl⟩
  let R := fun j => ∀ y, M.atPair f j y ↔ M.atPair g j y
  have dr : D e R := by
    unfold R
    apply D.all
    exact (V.atPair Z F.up X.up (last e)).iff (V.atPair Z G.up X.up (last e))
  by_cases h : ∃ j, M.mem j n ∧ ¬ R j
  · obtain ⟨j,hj,ne,minj⟩ := least Z s n _ dr.neg h
    have eq : Agree M f g j := by
      intro i hi
      by_cases hin : M.mem i n
      · exact Classical.byContradiction fun H => minj i hin H hi
      · exact fun _ => ⟨fun p => (hin (value Z hf p).1).elim,fun p => (hin (value Z hg p).1).elim⟩
    have fj := hf.2 _ hj
    have gj := hg.2 _ hj
    rcases hb.2.2 _ _ fj.1 gj.1 with he|lt|gt
    · apply False.elim
      apply ne
      intro x
      constructor
      · intro hx
        rw [(value Z hf hx).2,he]; exact gj.2
      · intro hx
        rw [(value Z hg hx).2,← he]; exact fj.2
    · exact .inr (.inl ⟨_,hj,eq,_,_,fj.2,gj.2,lt⟩)
    · exact .inr (.inr ⟨_,hj,fun i hi a => (eq i hi a).symm,_,_,gj.2,fj.2,gt⟩)
  · apply Or.inl
    apply map_ext Z hf hg
    intro i hi
    have r : R i := Classical.byContradiction fun H => h ⟨i,hi,H⟩
    exact (value Z hg ((r _).mp (hf.2 _ hi).2)).2

theorem lex_trans (Z : ZF M) {n b f g h : M.obj} (hn : M.Ordinal n) (hb : M.Ordinal b)
    (hg : M.Map g n b) (hh : M.Map h n b)
    (p : Before M n f g) (q : Before M n g h) : Before M n f h := by
  obtain ⟨i,hi,fi,x,y,fx,gy,xy⟩ := p
  obtain ⟨j,hj,gj,z,w,gz,hw,zw⟩ := q
  rcases hn.2.2 _ _ hi hj with rfl|lt|gt
  · have eq := (value Z hg gy).2.trans (value Z hg gz).2.symm
    subst z
    have wh := (hh.2 _ hj).1
    rw [← (value Z hh hw).2] at wh
    exact ⟨_,hi,fun k hk a => (fi k hk a).trans (gj k hk a),_,_,fx,hw,hb.2.1 _ wh _ zw _ xy⟩
  · exact ⟨_,hi,fun k hk a => (fi k hk a).trans (gj k (hn.2.1 _ hj _ lt _ hk) a),
      _,_,fx,(gj _ lt _).mp gy,xy⟩
  · exact ⟨_,hj,fun k hk a => (fi k (hn.2.1 _ hi _ gt _ hk) a).trans (gj k hk a),
      _,_,(fi _ gt _).mpr gz,hw,zw⟩

/-- The well-order is an internal relation and the least-element clause
ranges over internal nonempty subsets, not over Lean predicates. -/
def WellOrders (M : Sets) (W S : M.obj) : Prop :=
  (∀ p, M.mem p W → ∃ f g, M.mem f S ∧ M.mem g S ∧ p = M.ordered f g) ∧
  (∀ f, M.mem f S → ¬ M.atPair W f f) ∧
  (∀ f g, M.mem f S → M.mem g S → f = g ∨ M.atPair W f g ∨ M.atPair W g f) ∧
  (∀ f g h, M.atPair W f g → M.atPair W g h → M.atPair W f h) ∧
  ∀ T, M.sub T S → (∃ f, M.mem f T) → ∃ f, M.mem f T ∧ ∀ g, M.mem g T → ¬ M.atPair W g f

theorem lex_order (Z : ZF M) {n b S : M.obj} (hn : M.mem n M.omega)
    (hb : M.Ordinal b) (hs : ∀ f, M.mem f S → M.Map f n b) :
    ∃ W, WellOrders M W S ∧ ∀ f g, M.atPair W f g ↔ M.mem f S ∧ M.mem g S ∧ Before M n f g := by
  let s := push n (fun _ => S)
  let e : Env M M.obj := ⟨fun x => push x s⟩
  have N : V e (fun _ => n) := ⟨1,fun _ => rfl⟩
  have T : V e (fun _ => S) := ⟨2,fun _ => rfl⟩
  have X : V e id := ⟨0,fun _ => rfl⟩
  have d : D e (fun p => ∃ f g, M.mem f S ∧ M.mem g S ∧ Before M n f g ∧ p = M.ordered f g) := by
    apply D.ex
    apply D.ex
    have F := (last e).up
    have G := last e.up
    exact (F.mem T.up.up).and ((G.mem T.up.up).and
      ((V.before Z N.up.up F G).and (V.ordered Z F G X.up.up)))
  obtain ⟨W,hW⟩ := separate Z s (box M S S) _ d
  have rel : ∀ f g, M.atPair W f g ↔ M.mem f S ∧ M.mem g S ∧ Before M n f g := by
    intro f g
    constructor
    · intro p
      obtain ⟨_,a,b',ha,hb',q,x⟩ := (hW _).mp p
      obtain ⟨rfl,rfl⟩ := ord_inj Z x
      exact ⟨ha,hb',q⟩
    · rintro ⟨x,y,z⟩
      exact (hW _).mpr ⟨box_mem Z x y,_,_,x,y,z,rfl⟩
  refine ⟨W,⟨?_,?_,?_,?_,?_⟩,rel⟩
  · intro p hp
    obtain ⟨_,f,g,hf,hg,_,eq⟩ := (hW _).mp hp
    exact ⟨f,g,hf,hg,eq⟩
  · intro f hf E
    obtain ⟨j,_,_,x,y,hx,hy,hxy⟩ := ((rel _ _).mp E).2.2
    have q := (value Z (hs _ hf) hx).2.trans (value Z (hs _ hf) hy).2.symm
    subst y
    exact not_mem_self Z x hxy
  · intro f g hf hg
    rcases lex_total Z hb (hs _ hf) (hs _ hg) with q|q|q
    · exact .inl q
    · exact .inr (.inl ((rel _ _).mpr ⟨hf,hg,q⟩))
    · exact .inr (.inr ((rel _ _).mpr ⟨hg,hf,q⟩))
  · intro f g h p q
    obtain ⟨hf,hg,k⟩ := (rel _ _).mp p
    obtain ⟨_,hh,l⟩ := (rel _ _).mp q
    exact (rel _ _).mpr ⟨hf,hh,lex_trans Z (nat_ord Z _ hn) hb (hs _ hg) (hs _ hh) k l⟩
  · intro U hU ne
    obtain ⟨f,hf,minf⟩ := lex_least Z hn (fun f h => hs _ (hU f h)) ne
    exact ⟨f,hf,fun g hg k => minf g hg ((rel _ _).mp k).2.2⟩

end IU622
