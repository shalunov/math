import Std
namespace IU872.ZF
universe u
structure Ops (V : Type u) where
  E : V → V → Prop
  pair : V → V → V
  union : V → V
  pow : V → V
  zero : V
  N : V
/-- Only projections from a finite context can be used as variables.
The context is part of the formula index. -/
class Context (V X : Type u) where
  name : (X → V) → Prop

instance base (V : Type u) : Context V V := ⟨fun f => f = id⟩
instance more (V X : Type u) [c : Context V X] : Context V (X × V) :=
  ⟨fun f => f = Prod.snd ∨ ∃ g, c.name g ∧ f = fun z => g z.1⟩

namespace Ops
variable {V : Type u} (M : Ops V)
def op (x y : V) := M.pair (M.pair x x) (M.pair x y)
def succ (x : V) := M.union (M.pair x (M.pair x x))
def Sub (x y : V) := ∀ z, M.E z x → M.E z y
def App (f x y : V) := M.E (M.op x y) f
def IsFun (f a b : V) :=
  (∀ z, M.E z f → ∃ x y, M.E x a ∧ M.E y b ∧ z = M.op x y) ∧
  ∀ x, M.E x a → ∃ y, M.E y b ∧ M.App f x y ∧ ∀ z, M.App f x z → z = y
def Ind (a : V) := M.E M.zero a ∧ ∀ n, M.E n a → M.E (M.succ n) a
inductive Term (M : Ops V) : {X : Type u} → [_inst : Context V X] → (X → V) → Prop where
  | c {X : Type u} [Context V X] {a : V} : M.Term (fun _ : X => a)
  | root : M.Term (fun x : V => x)
  | last {X : Type u} [Context V X] : M.Term (fun x : X × V => x.2)
  | prev {X : Type u} [Context V X] {f : X → V} : M.Term f → M.Term (fun x : X × V => f x.1)
  | pair {X : Type u} [Context V X] {f g : X → V} : M.Term f → M.Term g → M.Term (fun x => M.pair (f x) (g x))
  | union {X : Type u} [Context V X] {f : X → V} : M.Term f → M.Term (fun x => M.union (f x))
  | pow {X : Type u} [Context V X] {f : X → V} : M.Term f → M.Term (fun x => M.pow (f x))
inductive FO (M : Ops V) : {X : Type u} → [_inst : Context V X] → (X → Prop) → Prop where
  | mem {X : Type u} [Context V X] {f g : X → V} : M.Term f → M.Term g → M.FO (fun x => M.E (f x) (g x))
  | eq {X : Type u} [Context V X] {f g : X → V} : M.Term f → M.Term g → M.FO (fun x => f x = g x)
  | neg {X : Type u} [Context V X] {p : X → Prop} : M.FO p → M.FO (fun x => ¬ p x)
  | and {X : Type u} [Context V X] {p q : X → Prop} : M.FO p → M.FO q → M.FO (fun x => p x ∧ q x)
  | or {X : Type u} [Context V X] {p q : X → Prop} : M.FO p → M.FO q → M.FO (fun x => p x ∨ q x)
  | imp {X : Type u} [Context V X] {p q : X → Prop} : M.FO p → M.FO q → M.FO (fun x => p x → q x)
  | iff {X : Type u} [Context V X] {p q : X → Prop} : M.FO p → M.FO q → M.FO (fun x => p x ↔ q x)
  | ex {X : Type u} [Context V X] {p : X → V → Prop} : M.FO (fun z : X × V => p z.1 z.2) → M.FO (fun x => ∃ y, p x y)
  | all {X : Type u} [Context V X] {p : X → V → Prop} : M.FO (fun z : X × V => p z.1 z.2) → M.FO (fun x => ∀ y, p x y)
  | subst₂ {X : Type u} [Context V X] {p : V → V → Prop} {f g : X → V} :
      M.FO (fun z : V × V => p z.1 z.2) → M.Term f → M.Term g →
      M.FO (fun x => p (f x) (g x))
structure Model : Prop where
  ext : ∀ {x y}, (∀ z, M.E z x ↔ M.E z y) → x = y
  pair : ∀ {x y z}, M.E z (M.pair x y) ↔ z = x ∨ z = y
  union : ∀ {x z}, M.E z (M.union x) ↔ ∃ y, M.E y x ∧ M.E z y
  pow : ∀ {x z}, M.E z (M.pow x) ↔ M.Sub z x
  empty : ∀ {x}, ¬ M.E x M.zero
  ind : M.Ind M.N
  least : ∀ {a}, M.Ind a → M.Sub M.N a
  foundation : ∀ {a}, (∃ x, M.E x a) → ∃ x, M.E x a ∧ ∀ y, M.E y x → ¬ M.E y a
  sep : ∀ (a : V) (p : V → Prop), M.FO p → ∃ b, ∀ z, M.E z b ↔ M.E z a ∧ p z

abbrev El (A : V) := {x : V // M.E x A}
def Cover (q X D : V) := M.IsFun q X D ∧ ∀ d, M.E d D → ∃ x, M.E x X ∧ M.App q x d
variable {M}
theorem Term.op {X : Type u} [Context V X] {f g : X → V} (hf : M.Term f) (hg : M.Term g) :
    M.Term (fun x => M.op (f x) (g x)) := .pair (.pair hf hf) (.pair hf hg)
theorem Term.succ {X : Type u} [Context V X] {f : X → V} (hf : M.Term f) :
    M.Term (fun x => M.succ (f x)) := .union (.pair hf (.pair hf hf))
theorem FO.app {X : Type u} [Context V X] {f g t : X → V} (hf : M.Term f) (hg : M.Term g) (ht : M.Term t) :
    M.FO (fun x => M.App (f x) (g x) (t x)) := .mem (.op hg ht) hf
macro "zf_form" : tactic => `(tactic|
  repeat' first
  | exact IU872.ZF.Ops.Term.c
  | exact IU872.ZF.Ops.Term.root
  | exact IU872.ZF.Ops.Term.last

  | apply IU872.ZF.Ops.Term.pair
  | apply IU872.ZF.Ops.Term.union
  | apply IU872.ZF.Ops.Term.pow
  | apply IU872.ZF.Ops.FO.mem
  | apply IU872.ZF.Ops.FO.eq
  | apply IU872.ZF.Ops.FO.neg
  | apply IU872.ZF.Ops.FO.and
  | apply IU872.ZF.Ops.FO.or
  | apply IU872.ZF.Ops.FO.imp
  | apply IU872.ZF.Ops.FO.iff
  | apply IU872.ZF.Ops.FO.ex
  | apply IU872.ZF.Ops.FO.all
  | exact (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.root)
  | exact (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.last)
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.root))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.last))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.root)))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.last)))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.root))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.last))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.root)))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.last)))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.root))))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.last))))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.root)))))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.last)))))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.root))))))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.last))))))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.root)))))))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.last)))))))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.root))))))))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.last))))))))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.root)))))))))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.last)))))))))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.root))))))))))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.last))))))))))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.root)))))))))))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.last)))))))))))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.root))))))))))))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.last))))))))))))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.root)))))))))))))))
  | exact (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev (IU872.ZF.Ops.Term.prev IU872.ZF.Ops.Term.last)))))))))))))))
  )

namespace Model
variable (h : M.Model) {a b x y z w f : V}
include h

theorem succ : M.E x (M.succ y) ↔ M.E x y ∨ x = y := by
  rw [Ops.succ, h.union]
  constructor
  · rintro ⟨t,ht,hm⟩
    rcases h.pair.mp ht with rfl | rfl
    · exact .inl hm
    · exact .inr ((h.pair.mp hm).elim id id)
  · rintro (hm|rfl)
    · exact ⟨y,h.pair.mpr (.inl rfl),hm⟩
    · exact ⟨_,h.pair.mpr (.inr rfl),h.pair.mpr (.inl rfl)⟩

private theorem singleton_eq (e : M.pair x x = M.pair z w) : x = z ∧ x = w := by
  have t (k) (hk : M.E k (M.pair z w)) : x = k := by
    rw [← e] at hk
    exact ((h.pair.mp hk).elim id id).symm
  exact ⟨t _ (h.pair.mpr (.inl rfl)), t _ (h.pair.mpr (.inr rfl))⟩

theorem op_inj : M.op x y = M.op z w ↔ x = z ∧ y = w := by
  constructor
  · intro e
    have get (i) (hi : M.E i (M.op x y)) : M.E i (M.op z w) := e ▸ hi
    have ex : x = z := by
      rcases h.pair.mp (get _ (h.pair.mpr (.inl rfl))) with he|he <;>
        exact (h.singleton_eq he).1
    subst z
    refine ⟨rfl, ?_⟩
    have t {i j} (eq : M.op x i = M.op x j) : i = x ∨ i = j := by
      have t1 : M.E (M.pair x i) (M.op x j) := eq ▸ h.pair.mpr (.inr rfl)
      rcases h.pair.mp t1 with k | k
      · exact .inl (h.singleton_eq k.symm).2.symm
      · exact h.pair.mp (k ▸ (show M.E i (M.pair x i) from h.pair.mpr (.inr rfl)))
    rcases t e with he|he
    · exact (t e.symm).elim (fun hw => he.trans hw.symm) Eq.symm
    · exact he
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem exists_prod (a b : V) :
    ∃ d, ∀ z, M.E z d ↔ ∃ x y, M.E x a ∧ M.E y b ∧ z = M.op x y := by
  let c := M.union (M.pair a b)
  obtain ⟨d,hd⟩ := h.sep (M.pow (M.pow c))
    (fun z => ∃ x y, M.E x a ∧ M.E y b ∧ z = M.op x y) (by zf_form)
  refine ⟨d, fun z => (hd z).trans ⟨And.right,fun t => ⟨?_,t⟩⟩⟩
  obtain ⟨x,y,hx,hy,rfl⟩ := t
  have tx : M.E x c := h.union.mpr ⟨_,h.pair.mpr (.inl rfl),hx⟩
  have ty : M.E y c := h.union.mpr ⟨_,h.pair.mpr (.inr rfl),hy⟩
  apply h.pow.mpr
  intro t ht
  apply h.pow.mpr
  intro k hk
  rcases h.pair.mp ht with rfl|rfl
  · rcases h.pair.mp hk with rfl|rfl <;> exact tx
  · rcases h.pair.mp hk with rfl|rfl
    · exact tx
    · exact ty

noncomputable def prod (h : M.Model) (a b : V) : V := (h.exists_prod a b).choose

theorem prod_iff : M.E z (h.prod a b) ↔ ∃ x y, M.E x a ∧ M.E y b ∧ z = M.op x y :=
  (h.exists_prod a b).choose_spec z

theorem op_mem : M.E (M.op x y) (h.prod a b) ↔ M.E x a ∧ M.E y b := by
  rw [h.prod_iff]
  constructor
  · rintro ⟨u,v,hu,hv,e⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    exact ⟨hu,hv⟩
  · exact fun ⟨hx,hy⟩ => ⟨_,_,hx,hy,rfl⟩

private theorem exists_space (a b : V) : ∃ d, ∀ f, M.E f d ↔ M.IsFun f a b := by
  obtain ⟨d,hd⟩ := h.sep (M.pow (h.prod a b)) (fun f => M.IsFun f a b) (by zf_form)
  exact ⟨d,fun f => (hd f).trans ⟨And.right,fun t => ⟨h.pow.mpr
    (fun x hx => h.prod_iff.mpr (t.1 x hx)),t⟩⟩⟩

noncomputable def space (h : M.Model) (a b : V) : V := (h.exists_space a b).choose
theorem space_iff : M.E f (h.space a b) ↔ M.IsFun f a b := (h.exists_space a b).choose_spec f

theorem app_mem (hf : M.IsFun f a b) (hx : M.App f x y) : M.E x a ∧ M.E y b :=
  h.op_mem.mp (h.prod_iff.mpr (hf.1 _ hx))

theorem app_unique (hf : M.IsFun f a b) (hx : M.App f x y) (hz : M.App f x z) : y = z := by
  obtain ⟨_,_,_,hu⟩ := hf.2 x (h.app_mem hf hx).1
  exact (hu _ hx).trans (hu _ hz).symm

theorem fun_ext {g : V} (hf : M.IsFun f a b) (hg : M.IsFun g a b)
    (he : ∀ x, M.E x a → ∀ y, M.App f x y → M.App g x y) : f = g := by
  apply h.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x,y,hx,_,rfl⟩ := hf.1 _ hz
    exact he _ hx _ hz
  · intro hz
    obtain ⟨x,y,hx,_,rfl⟩ := hg.1 _ hz
    obtain ⟨w,_,hw,_⟩ := hf.2 x hx
    rw [h.app_unique hg hz (he _ hx _ hw)]
    exact hw

theorem graph (a b : V) (p : V → V → Prop) (hp : M.FO (fun z : V × V => p z.1 z.2)) :
    ∃ g, M.Sub g (h.prod a b) ∧ ∀ x y, M.App g x y ↔ M.E x a ∧ M.E y b ∧ p x y := by
  have t : M.FO (fun z => ∃ x y, z = M.op x y ∧ p x y) := by
    apply FO.ex
    apply FO.ex
    apply FO.and
    · zf_form
    · exact FO.subst₂ (p := p) hp (.prev .last) .last
  obtain ⟨g,hg⟩ := h.sep (h.prod a b) _ t
  refine ⟨g, fun z hz => ((hg z).mp hz).1, ?_⟩
  intro x y
  rw [App,hg,h.op_mem]
  constructor
  · rintro ⟨⟨hx,hy⟩,u,v,e,hp'⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    exact ⟨hx,hy,hp'⟩
  · exact fun ⟨hx,hy,ht⟩ => ⟨⟨hx,hy⟩,_,_,rfl,ht⟩

theorem function (a b : V) (p : V → V → Prop) (hp : M.FO (fun z : V × V => p z.1 z.2))
    (ht : ∀ x, M.E x a → ∃ y, M.E y b ∧ p x y ∧ ∀ z, M.E z b → p x z → z = y) :
    ∃ g, M.IsFun g a b ∧ ∀ x y, M.App g x y ↔ M.E x a ∧ M.E y b ∧ p x y := by
  obtain ⟨g,hs,hg⟩ := h.graph a b p hp
  refine ⟨g, ⟨fun z hz => h.prod_iff.mp (hs _ hz),?_⟩,hg⟩
  intro x hx
  obtain ⟨y,hy,hp',hu⟩ := ht x hx
  refine ⟨y,hy,(hg x y).mpr ⟨hx,hy,hp'⟩,fun z hz => ?_⟩
  exact hu z ((hg x z).mp hz).2.1 ((hg x z).mp hz).2.2

end Model
end Ops
end IU872.ZF
