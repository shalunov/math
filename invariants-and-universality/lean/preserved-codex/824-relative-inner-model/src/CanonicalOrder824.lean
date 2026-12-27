import AllNames824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

def namedBy (M : Sets.{u}) (p x i : M.obj) := denotes M p i x
def nameF (w z p x i : Nat) := F.denotesF w z p i x
def leastName (M : Sets.{u}) (p x i : M.obj) := least M (namedBy M p) x i
def precedes (M : Sets.{u}) (p x y : M.obj) :=
  ∃ i j, leastName M p x i ∧ leastName M p y j ∧ M.mem i j
def precedesF (w z p x y : Nat) := someQ (someQ
  (both (firstF nameF (w+2) (z+2) (p+2) (x+2) 1)
    (both (firstF nameF (w+2) (z+2) (p+2) (y+2) 0) (.mem 1 0))))

def wellOrder (M : Sets.{u}) (A E : M.obj) :=
  Rank.wf M A E ∧
  (∀ x y, M.mem x A → M.mem y A → x = y ∨ M.atPair E x y ∨ M.atPair E y x) ∧
  (∀ x y z, M.mem x A → M.mem y A → M.mem z A →
    M.atPair E x y → M.atPair E y z → M.atPair E x z)
variable {p x y i j : M.obj}
include h

theorem name_ok (p : M.obj) : presents M p (namedBy M p) nameF := by
  intro v w z d i a e u t
  subst p
  exact F.denotes_ok h _ _ _ _ _ _ e u

theorem precedes_ok (p : M.obj) : presents M p (precedes M p) precedesF := by
  intro v w z d i a u e t
  have g := first_ok (name_ok h p)
  have l := fun x y => g (push y (push x v)) (w+2) (z+2) (d+2) (i+2) 1 u e t
  have r := fun x y => g (push y (push x v)) (w+2) (z+2) (d+2) (a+2) 0 u e t
  simp only [precedesF,some_ok,both_ok,l,r,mem_ok,push,precedes,leastName]

omit h in
theorem denotes_ord (v : denotes M p i x) : M.Ordinal i := by
  obtain ⟨_,_,r,t⟩ := v
  exact (r _ _ _ t).2.1
theorem has_name (v : inside M p x) : ∃ i, leastName M p x i := by
  obtain ⟨i,u⟩ := named_of_inside h v
  exact least_exists h (name_ok h p) (denotes_ord u) u
theorem before_names (a : leastName M p x i) (b : leastName M p y j) :
    precedes M p x y ↔ M.mem i j := by
  constructor
  · rintro ⟨_,_,u,v,t⟩
    rw [least_unique h u a,least_unique h v b] at t
    exact t
  · exact fun t => ⟨_,_,a,b,t⟩

theorem least_member {A : M.obj} (m : ∀ x, M.mem x A → inside M p x) (e : A ≠ M.empty) :
    ∃ x, M.mem x A ∧ ∀ y, M.mem y A → ¬precedes M p y x := by
  obtain ⟨B,g⟩ := collect_least h (S := A) (name_ok h p) (by
    intro x u
    obtain ⟨i,v⟩ := named_of_inside h (m _ u)
    exact ⟨i,denotes_ord v,v⟩)
  obtain ⟨x,u⟩ := h.inhabited_of_ne e
  obtain ⟨i,b⟩ := has_name h (m _ u)
  obtain ⟨j,r,t⟩ := h.foundation B (h.ne_empty ((g i).mpr ⟨x,u,b⟩))
  obtain ⟨x,a,w⟩ := (g _).mp r
  refine ⟨x,a,?_⟩
  intro y v d
  obtain ⟨k,z⟩ := has_name h (m _ v)
  exact t k ((before_names h z w).mp d) ((g k).mpr ⟨y,v,z⟩)

theorem well_order {A : M.obj} (m : ∀ x, M.mem x A → inside M p x) :
    ∃ E, wellOrder M A E ∧ ∀ x y, M.atPair E x y ↔ M.mem x A ∧ M.mem y A ∧ precedes M p y x := by
  let q := someQ (someQ (both (ord 2 1 0) (both (.mem 1 3)
    (both (.mem 0 3) (precedesF 4 5 6 0 1)))))
  let s := push A (push M.omega (push M.empty fun _ => p))
  obtain ⟨E,e⟩ := h.separation q s (M.power (M.power A))
  have r : ∀ x y, M.atPair E x y ↔ M.mem x A ∧ M.mem y A ∧ precedes M p y x := by
    intro x y
    rw [Sets.atPair,e]
    have v := fun a b => precedes_ok h p (push b (push a (push (M.ordered x y) s))) 4 5 6 0 1 rfl rfl rfl
    simp only [q,some_ok,both_ok,ord_ok _ h,mem_ok,v,push,s]
    constructor
    · rintro ⟨_,_,_,k,t⟩
      obtain ⟨rfl,rfl⟩ := h.ordered_inj k
      exact t
    · exact fun z => ⟨h.ordered_in z.1 z.2.1,_,_,rfl,z⟩
  refine ⟨E,⟨?_,?_,?_⟩,r⟩
  · intro S sub ne
    obtain ⟨x,u,v⟩ := least_member h (fun _ t => m _ (sub _ t)) ne
    exact ⟨x,u,fun y t g => v y t ((r ..).mp g).2.2⟩
  · intro x y u v
    obtain ⟨i,b⟩ := has_name h (m _ u)
    obtain ⟨j,d⟩ := has_name h (m _ v)
    rcases h.compare b.1 d.1 with rfl|z|z
    · exact .inl (names_unique h b.2.1 d.2.1)
    · exact .inr (.inr ((r ..).mpr ⟨v,u,_,_,b,d,z⟩))
    · exact .inr (.inl ((r ..).mpr ⟨u,v,_,_,d,b,z⟩))
  · intro x y z u v w xy yz
    obtain ⟨i,b⟩ := has_name h (m _ u)
    obtain ⟨j,d⟩ := has_name h (m _ v)
    obtain ⟨k,f⟩ := has_name h (m _ w)
    have ji := (before_names h d b).mp ((r ..).mp xy).2.2
    have kj := (before_names h f d).mp ((r ..).mp yz).2.2
    exact (r ..).mpr ⟨u,w,_,_,f,b,b.1.1 _ ji _ kj⟩
end Brief824.Relative
