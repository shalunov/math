import Mathlib.Topology.Separation.DisjointCover
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.Nodup
import Mathlib.Topology.Baire.CompleteMetrizable

open Set Filter Topology Function TopologicalSpace
open scoped Classical
namespace IU355
abbrev C := ℕ → Bool
abbrev X := ℕ → C

def Local {A : Type} (f : X → A) := ∀ x, ∀ᶠ y in 𝓝 x, f y = f x

theorem select {A : Type} (R : X → A → Prop)
    (h : ∀ x, ∃ a, ∀ᶠ y in 𝓝 x, R y a) :
    ∃ f, Local f ∧ ∀ x, R x (f x) := by
  choose a ha using h
  choose U sub op mem using fun x => mem_nhds_iff.mp (ha x)
  have cov : ⋃ i, U i = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x,mem x⟩
  obtain ⟨_,V,le,allV,dis⟩ :=
    (IsOpenCover.of_sets op cov).exists_finite_nonempty_disjoint_clopen_cover
  choose u hu using fun i => (le i).2
  choose j hj using fun x => mem_iUnion.mp (allV (mem_univ x))
  refine ⟨fun x => a (u (j x)),fun x => ?_,fun x => sub _ (hu _ (hj x))⟩
  filter_upwards [(V (j x)).isOpen.mem_nhds (hj x)] with y hy
  have eq : j y = j x := by
    by_contra ne
    exact Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (dis ne)) (hj y) hy
  rw [eq]

def tag (b : Bool) (z : C) : C := fun n => Nat.casesOn n b z

theorem tag_cont (b : Bool) : Continuous (tag b) := by
  apply continuous_pi
  rintro (_ | n)
  · exact continuous_const
  · exact continuous_apply n

theorem tag_eq {a b : Bool} {z w : C} (h : tag a z = tag b w) : a = b ∧ z = w :=
  ⟨congrFun h 0,funext fun n => congrFun h (n+1)⟩

def bit (x : X) (n : ℕ) := x (Nat.unpair n).1 (Nat.unpair n).2

theorem bit_local (n : ℕ) : Local (fun x => bit x n) := by
  intro x
  have c : Continuous (fun y : X => bit y n) :=
    (continuous_apply _).comp (continuous_apply _)
  exact ((isOpen_discrete ({bit x n} : Set Bool)).preimage c).mem_nhds (Set.mem_preimage.mpr rfl)

def Fresh (x : X) (i : ℕ) := ∀ j : Fin i, x i ≠ x j
def Test (x : X) (i d : ℕ) := ∀ j : Fin i, ∃ l : Fin d, x i l ≠ x j l

theorem test_local (i d : ℕ) : Local (fun x => Test x i d) := by
  intro x
  have fixed (k : ℕ) : ∀ᶠ y in 𝓝 x, ∀ l : Fin d, y k l = x k l := by
    exact eventually_all.mpr fun l => by simpa [bit] using bit_local (Nat.pair k l) x
  filter_upwards [fixed i, eventually_all.mpr (fun j : Fin i => fixed j)] with y a b
  simp only [Test,a,b]

theorem test_fresh {x : X} {i d : ℕ} (h : Test x i d) : Fresh x i := by
  intro j e
  obtain ⟨l,ne⟩ := h j
  exact ne (congrFun e l)

theorem fresh_test {x : X} {i : ℕ} (h : Fresh x i) : ∃ d, Test x i d := by
  choose l hl using fun j => Function.ne_iff.mp (h j)
  exact ⟨Finset.univ.sup l + 1,fun j =>
    ⟨⟨l j,Nat.lt_succ_of_le (Finset.le_sup (f := l) (Finset.mem_univ j))⟩,hl j⟩⟩

theorem fresh_eq {x : X} {i j : ℕ} (a : Fresh x i) (b : Fresh x j)
    (e : x i = x j) : i = j :=
  le_antisymm (le_of_not_gt fun h => a ⟨j,h⟩ e) (le_of_not_gt fun h => b ⟨i,h⟩ e.symm)

inductive Key where
  | dot (m : ℕ)
  | mark (m : ℕ) (b : Bool)
  | row (i k : ℕ)
open Key
abbrev Word := List Key

def payload (x : X) : Key → ℕ × C
  | dot m => (m, tag false (fun _ => false))
  | mark m b => (Nat.pair m b.toNat, tag false (fun _ => true))
  | row i k => (k, tag true (x i))

def valid (x : X) (n : ℕ) : Key → Prop
  | dot _ => True
  | mark m _ => m < n
  | row i _ => Fresh x i

theorem same_kind {x y : X} {a b : Key} (e : payload x a = payload y b) :
    a = b ∨ ∃ i j k, a = row i k ∧ b = row j k ∧ x i = y j := by
  cases a <;> cases b <;> unfold payload at e
  all_goals obtain ⟨e1,e2⟩ := Prod.mk.inj e
  all_goals obtain ⟨e3,e4⟩ := tag_eq e2
  all_goals try contradiction
  all_goals try exact absurd (congrFun e4 0) (by decide)
  · exact .inl (congrArg dot e1)
  · obtain ⟨rfl,h⟩ := Nat.pair_eq_pair.mp e1
    have inj : Injective Bool.toNat := by
      intro u v
      cases u <;> cases v <;> decide
    exact .inl (congrArg _ (inj h))
  · exact .inr ⟨_,_,_,rfl,congrArg _ e1.symm,e4⟩

structure Good (x : X) (n : ℕ) (p : Word) : Prop where
  nd : p.Nodup
  ok : ∀ a ∈ p, valid x n a

theorem Good.inj {x n p} (h : Good x n p) {a b} (ha : a ∈ p) (hb : b ∈ p)
    (e : payload x a = payload x b) : a = b := by
  rcases same_kind e with h' | ⟨i,j,k,rfl,rfl,e'⟩
  · exact h'
  · rw [fresh_eq (h.ok _ ha : Fresh x i) (h.ok _ hb : Fresh x j) e']

theorem Good.local_ok {x n p} (h : Good x n p) : ∀ᶠ y in 𝓝 x, Good y n p := by
  have ok : ∀ᶠ y in 𝓝 x, ∀ a ∈ p, valid y n a := by
    refine (eventually_all_finite (List.finite_toSet p)).mpr ?_
    intro a ha
    have hx := h.ok a ha
    cases a with
    | row i k =>
      obtain ⟨d,hd⟩ := fresh_test hx
      filter_upwards [test_local i d x] with y e
      exact test_fresh (e.symm ▸ hd : Test y i d)
    | _ => exact Eventually.of_forall (fun _ => hx)
  exact ok.mono fun _ a => ⟨h.nd,a⟩

end IU355
