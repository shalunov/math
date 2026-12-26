import GameTerms621
open IU16410
namespace IU621
universe u

structure Board (M : Sets.{u}) where
  B : M.obj
  space : IU611.Space M B
  L : M.obj
  N : M.obj
  labels : M.Map L M.omega (Cantor M)
  lengths : M.Map N M.omega M.omega
  onto : ∀ x n, M.mem n M.omega →
    ∃ i, M.mem i M.omega ∧ Near M x n (M.app L i) ∧ M.app N i = n

namespace Board
variable {M : Sets.{u}} [iu : IU611.ZF M] (b : Board M)
local infixl:80 " ◃ " => IU611.get M

def Plays (x n z : M.obj) : Prop :=
  ∀ i, M.mem i n → Near M (b.L ◃ (x ◃ i)) (b.N ◃ (x ◃ i)) z

def Both (x y n m z : M.obj) : Prop := b.Plays x n z ∧ b.Plays y m z

def Pays (A x y : M.obj) : Prop :=
  (∀ i, M.mem i M.omega → (∃ z, M.mem z (Cantor M) ∧ b.Both x y i i z) →
    ∃ z, M.mem z (Cantor M) ∧ b.Both x y (M.succ i) i z) ∧
  ∀ z, M.mem z (Cantor M) → b.Both x y M.omega M.omega z → M.mem z A

def front (M : Sets.{u}) (first : Bool) (i : M.obj) : M.obj :=
  if first then M.succ i else i

def Safe (first : Bool) (f x i z : M.obj) : Prop :=
  b.Both x (f ◃ x) i (front M first i) z

theorem playsDef : D3 M b.Plays := by
  intro C x n z hx hn hz
  unfold Plays
  apply Ctx.all
  have k := (Ctx.val hx).up.get C.hd
  exact Ctx.imp (Ctx.mem C.head (Ctx.lift hn))
    (Ctx.tri (R := Near M) (nearDef M) ((C.next.cn b.L).get k) ((C.next.cn b.N).get k)
      (Ctx.val hz).up)

theorem bothDef {C : Ctx M} {x y n m z : C.env → M.obj}
    (a : C.Value x) (d : C.Value y) (v : C.Value n) (w : C.Value m) (u : C.Value z) :
    C.Pred (fun t => b.Both (x t) (y t) (n t) (m t) (z t)) :=
  Ctx.conj (Ctx.tri (R := b.Plays) b.playsDef a v u) (Ctx.tri (R := b.Plays) b.playsDef d w u)

theorem paysDef (A : M.obj) : D2 M (b.Pays A) := by
  intro C x y hx hy
  have h := from611 M
  unfold Pays
  refine Ctx.conj ?_ ?_
  · apply Ctx.all
    refine Ctx.imp (Ctx.mem C.head (Ctx.const _ _)) (Ctx.imp ?_ ?_)
    · apply Ctx.ex
      exact Ctx.conj (Ctx.mem C.next.head (Ctx.const _ _))
        (b.bothDef (Ctx.val hx).up.up (Ctx.val hy).up.up C.hd.up C.hd.up C.next.hd)
    · apply Ctx.ex
      exact Ctx.conj (Ctx.mem C.next.head (Ctx.const _ _))
        (b.bothDef (Ctx.val hx).up.up (Ctx.val hy).up.up (C.hd.up.suc h) C.hd.up C.next.hd)
  · apply Ctx.all
    exact Ctx.imp (Ctx.mem C.head (Ctx.const _ _)) (Ctx.imp
      (b.bothDef (Ctx.val hx).up (Ctx.val hy).up (C.next.cn _) (C.next.cn _) C.hd)
      (Ctx.mem C.head (Ctx.const _ _)))

theorem safeDef (first : Bool) (f : M.obj) : D3 M (b.Safe first f) := by
  intro C x n z hx hn hz
  have e : C.Value (fun t => front M first (n t)) := by
    cases first
    · exact Ctx.val hn
    · exact (Ctx.val hn).suc (from611 M)
  exact b.bothDef (Ctx.val hx) ((C.cn f).get (Ctx.val hx)) (Ctx.val hn) e (Ctx.val hz)

variable {b : Board M} {n m x y z i f A : M.obj} {first : Bool}

omit iu in
theorem Plays.sub (p : b.Plays x n z) (s : M.sub m n) : b.Plays x m z :=
  fun _ e => p _ (s _ e)

omit iu in
theorem Plays.same (p : b.Plays x n z) (e : IU611.Agree M n x y) : b.Plays y n z := by
  intro j hj
  rw [← e _ hj]
  exact p j hj

omit iu in
theorem Plays.add (p : b.Plays x n z) (h : ZF M)
    (t : Near M (b.L ◃ (x ◃ n)) (b.N ◃ (x ◃ n)) z) : b.Plays x (M.succ n) z := by
  intro j hj
  rcases h.succMem.mp hj with e|rfl
  · exact p _ e
  · exact t

theorem playsOpen (b : Board M) (hx : M.mem x b.B) (hn : M.mem n M.omega) :
    ∃ m, M.mem m M.omega ∧ ∀ i, M.mem i n → M.sub (b.N ◃ (x ◃ i)) m := by
  have h := from611 M
  have d : D1 M (fun n => ∃ m, M.mem m M.omega ∧
      ∀ i, M.mem i n → M.sub (b.N ◃ (x ◃ i)) m) := by
    intro C n u
    apply Ctx.ex
    refine Ctx.conj (Ctx.mem C.head (Ctx.const _ _)) ?_
    apply Ctx.all
    refine Ctx.imp (Ctx.mem C.next.head (Ctx.lift (Ctx.lift u))) ?_
    unfold Sets.sub
    apply Ctx.all
    have v := (C.next.next.next.cn b.N).get ((C.next.next.next.cn x).get C.next.hd.up)
    exact Ctx.imp (C.next.next.hd.memV v) (Ctx.mem C.next.next.head (Ctx.lift (Ctx.lift C.head)))
  apply h.induct d ⟨_,h.zero,fun _ e => (h.empty _ e).elim⟩ _ n hn
  rintro i hi ⟨l,hl,v⟩
  obtain ⟨m,hm,lm,km⟩ := h.upper hl (IU611.getVal b.lengths (IU611.natVal b.space hx hi))
  refine ⟨m,hm,?_⟩
  intro j hj
  rcases h.succMem.mp hj with t|rfl
  · exact fun _ e => lm _ (v _ t _ e)
  · exact km

theorem playsLocal (b : Board M) (hx : M.mem x b.B) (hn : M.mem n M.omega) :
    ∃ m, M.mem m M.omega ∧ ∀ z w, Near M z m w → (b.Plays x n z ↔ b.Plays x n w) := by
  obtain ⟨m,hm,e⟩ := b.playsOpen hx hn
  exact ⟨m,hm,fun _ _ v => ⟨fun p i hi => (p i hi).chain (v.cut (e _ hi)),
    fun p i hi => (p i hi).chain (v.rev.cut (e _ hi))⟩⟩

structure Strategy (b : Board M) (first : Bool) (A f : M.obj) : Prop where
  map : M.Map f b.B b.B
  cause : IU611.Causal M b.B f first
  active : ∀ x i, M.mem x b.B → M.mem i M.omega →
    (∃ z, M.mem z (Cantor M) ∧ b.Both x (f ◃ x) (M.succ i) (front M first i) z) →
    ∃ z, M.mem z (Cantor M) ∧ b.Safe first f x (M.succ i) z
  win : ∀ x z, M.mem x b.B → M.mem z (Cantor M) → b.Both x (f ◃ x) M.omega M.omega z →
    (∀ i, M.mem i M.omega → M.mem i (b.N ◃ (x ◃ i))) → (M.mem z A ↔ first = true)

theorem Strategy.causal (s : b.Strategy first A f) (hx : M.mem x b.B) (hy : M.mem y b.B)
    (hn : M.mem n M.omega) (a : IU611.Agree M n x y) :
    IU611.Agree M (front M first n) (f ◃ x) (f ◃ y) := by
  have h := from611 M
  intro i hi
  cases first
  · have e : M.mem i n := hi
    apply IU611.causalAt b.space s.map s.cause (h.omegaTrans _ hn _ e) hx hy
    exact IU611.agreeSub a (fun _ g => (h.succMem.mp g).elim
      (fun v => h.natTrans hn _ e _ v) (fun t => t ▸ e))
  · have e : M.mem i (M.succ n) := hi
    apply IU611.causalAt b.space s.map s.cause (h.omegaTrans _ (h.next hn) _ e) hx hy
    exact IU611.agreeSub a (fun _ g => (h.succMem.mp e).elim
      (fun v => h.natTrans hn _ v _ g) (fun t => t ▸ g))

theorem Strategy.move (s : b.Strategy first A f) (hx : M.mem x b.B) (hy : M.mem y b.B)
    (hn : M.mem n M.omega) (a : IU611.Agree M n x y)
    (p : b.Safe first f x n z) : b.Safe first f y n z :=
  ⟨p.1.same a,p.2.same (s.causal hx hy hn a)⟩

end Board
end IU621
