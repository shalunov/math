import IU1077Relations
set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Function Set Subgroup
variable {G : Type} [Group G]

/-- Numerical and word choices only. No group-theoretic properties are
included. The empty option at an even round adds no relations. -/
structure Choices (W : Alphabet G) where
  element : ℕ → G
  list : ℕ → List G
  root : ℕ → G
  half : ℕ → ℕ
  force : ∀ n, Option (W.S → closure {g | g ∈ list n})

namespace Choices
variable {W : Alphabet G} (c : Choices W)

def H (n : ℕ) := closure {g | g ∈ c.list n}
def m (n : ℕ) := 2*c.half n + 1
def even (L : Level G) (n : ℕ) : Level G :=
  match c.force n with
  | none => L
  | some w => L.add (L.forceWords W (c.H n) w)

def round : ℕ → Level G
  | 0 => ⟨⊥,inferInstance⟩
  | n+1 =>
    let L := round n
    c.even (L.odd (c.element n) (c.root n) (c.m n)) n

def intermediate (n : ℕ) :=
  (c.round n).odd (c.element n) (c.root n) (c.m n)
def stage (i : ℕ) :=
  if i % 2 = 0 then c.round (i / 2) else c.intermediate (i / 2)

theorem stage_even (n : ℕ) : c.stage (2*n) = c.round n := by
  unfold stage
  rw [show (2*n)%2 = 0 by omega,show (2*n)/2 = n by omega]
  exact ite_eq_left rfl

theorem stage_odd (n : ℕ) : c.stage (2*n+1) = c.intermediate n := by
  unfold stage
  rw [ite_eq_right (show (2*n+1)%2 ≠ 0 by omega),show (2*n+1)/2 = n by omega]

theorem mono_stage : Monotone (fun i => (c.stage i).N) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i%2 = 0
  · obtain ⟨n,rfl⟩ : ∃ n, i = 2*n := ⟨i/2,by omega⟩
    rw [stage_even,stage_odd]
    exact (c.round n).le_add _
  obtain ⟨n,rfl⟩ : ∃ n, i = 2*n+1 := ⟨i/2,by omega⟩
  rw [stage_odd,show 2*n+1+1 = 2*(n+1) by omega,stage_even]
  change (c.intermediate n).N ≤ (c.even (c.intermediate n) n).N
  unfold even
  cases c.force n with
  | none => exact le_rfl
  | some w => exact (c.intermediate n).le_add _

def tower : Tower G where
  N i := (c.stage i).N
  normal i := (c.stage i).normal
  mono := c.mono_stage

theorem terminal (n : ℕ) : (c.round n).N ≤ c.tower.total := by
  intro g hg
  refine ⟨2*n,?_⟩
  change g ∈ (c.stage (2*n)).N
  rw [stage_even]
  exact hg

def after (n : ℕ) : (c.round n).Q →* c.tower.Limit :=
  QuotientGroup.map _ _ (MonoidHom.id _) (c.terminal n)

theorem after_onto (n : ℕ) : Surjective (c.after n) := by
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective c.tower.total x
  exact ⟨(c.round n).π g,rfl⟩

theorem all_torsion (he : Surjective c.element)
    (hr : ∀ n, ¬ IsOfFinOrder ((c.round n).π (c.element n)) →
      ∃ k : ℕ, 0 < k ∧ ((c.round n).π (c.element n))^k ∈
        zpowers ((c.round n).π (c.root n))) (x : c.tower.Limit) :
    IsOfFinOrder x := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective c.tower.total x
  obtain ⟨n,rfl⟩ := he g
  have ht := (c.round n).odd_torsion _ _ (c.m n) (Nat.succ_pos _) (hr n)
  have hs : (c.intermediate n).N ≤ c.tower.total := by
    intro g hg
    refine ⟨2*n+1,?_⟩
    change g ∈ (c.stage (2*n+1)).N
    rw [stage_odd]
    exact hg
  exact (QuotientGroup.map _ _ (MonoidHom.id _) hs).isOfFinOrder ht

theorem forced (n : ℕ) (h : c.force n ≠ none) :
    (c.H n).map c.tower.toLimit = ⊤ := by
  have hh : (c.H n).map (c.round (n+1)).π = ⊤ := by
    change (c.H n).map (c.even (c.intermediate n) n).π = ⊤
    unfold even
    cases he : c.force n with
    | none => exact (h he).elim
    | some w => exact (c.intermediate n).force_image W (c.H n) w
  have h' := congrArg (Subgroup.map (c.after (n+1))) hh
  rw [map_map,Subgroup.map_top,MonoidHom.range_eq_top.mpr (c.after_onto _)] at h'
  exact h'

end Choices
end
end IU1077
