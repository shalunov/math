import IU4103Recursion
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]

/-- A record is the ordered triple (t, C, j). Here t is a stage,
C is an internally finite set of caps, and j is an internal vector. -/
def record (w a θ x : V) := ∃ t C j, rule x t C j ∧ le t a ∧ capList w θ a C ∧ vector j θ a
def recordF (w a θ x : Nat) : F :=
  (ex (ex (ex (both (ruleF (x+3) 2 1 0) (both (alt (.mem 2 (a+3)) (.eq 2 (a+3))) (both (capListF (w+3) (θ+3) (a+3) 1) (vectorF 0 (θ+3) (a+3))))))))

theorem recordS (s : Nat → V) (w a θ x : Nat) :
    sat (recordF w a θ x) s ↔ record (s w) (s a) (s θ) (s x) := by
  simp only [recordF,record,le,exS,andS,ruleS,orS,sat,capListS,vectorS,push]


theorem recordSet (H : ZF V) (w a θ : V) : internal (record w a θ) := by
  obtain ⟨b,hb⟩ := adjunction H a a
  obtain ⟨K,hK⟩ := capUniverse H w θ a
  obtain ⟨p,hp⟩ := pairBound H θ b
  obtain ⟨J,hJ⟩ := H.2.2.2.2.2.1 p
  obtain ⟨D,hD⟩ := pairBound H K J
  obtain ⟨B,hB⟩ := pairBound H b D
  obtain ⟨U,hU⟩ := sep H B (record w a θ)
    (recordF 1 2 3 0) (push w (push a (fun _ => θ)))
    (by intro; simp only [recordS,push])
  refine ⟨U,fun x => (hU x).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨t,C,j,⟨r,l,u⟩,ta,c,g⟩
  refine hB t r x ((hb t).mpr ta) (hD C j r ((hK C).mpr c) ((hJ j).mpr ?_) l) u
  intro z hz
  obtain ⟨i,v,ti,bv,k⟩ := g.1 z hz
  exact hp i v z ti ((hb v).mpr bv) k

def earlier (w a θ i T W : V) := ∀ k, k ∈ i → ∀ x, record w a θ x →
  grade x k → (x ∈ T ↔ x ∈ W)

/-- The stage predicate can be any first-order formula whose table reads
are confined to prior stages. All finite cap systems share this one set. -/
theorem capRecursion (H : ZF V) {w a θ : V} (ha : ord a) (p : F) (s : Nat → V)
    (reads : ∀ i, le i a → ∀ x, record w a θ x → grade x i → ∀ T W,
      earlier w a θ i T W → (stepAt p s T x ↔ stepAt p s W x)) :
    ∃ T : V, (∀ x, x ∈ T → record w a θ x) ∧
      ∀ i C j x, le i a → capList w θ a C → vector j θ a → rule x i C j →
        (x ∈ T ↔ stepAt p s T x) := by
  obtain ⟨U,u⟩ := recordSet H w a θ
  obtain ⟨b,hb⟩ := adjunction H a a
  have ob : ord b := by
    refine ⟨?_,fun i hi => transOfLe ha ((hb i).mp hi)⟩
    intro i ib k ki
    exact (hb k).mpr (.inl (subOfLe ha ((hb i).mp ib) k ki))
  have c : causal p s U b := by
    intro i ib x xu g T W h
    exact reads i ((hb i).mp ib) x ((u x).mp xu) g T W (fun k ki y hy =>
      h k ki y ((u y).mpr hy))
  obtain ⟨T,d,e⟩ := stageRecursion H ob c
  refine ⟨T,fun x k => (u x).mp (d x k),?_⟩
  intro i C j x l h g r
  obtain ⟨z,m,q⟩ := r
  exact e i ((hb i).mpr l) x ((u x).mpr ⟨i,C,j,⟨z,m,q⟩,l,h,g⟩) ⟨z,q⟩
end IU4103
