import IU1077MarkAxis
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {K M : ℕ} (P : Spin G K)
variable {f : ℤ → G} (u : P.Marked M f)
include u

omit u in
def Coherent := ∀ ⦃a b⦄, P.R a = P.R b → ∀ x y, P.d a x y = P.d b x y

theorem marks_differ (c : P.Coherent) : Injective (fun i => P.R (f i)) := by
  have ne (i j : ℤ) (l : i < j) : P.R (f i) ≠ P.R (f j) := by
    intro e
    have t := (P.mark_ahead u l).2
    rw [c e,P.sym] at t
    have := P.mark_back u l.le
    omega
  intro i j e
  exact le_antisymm (le_of_not_gt fun d => ne j i d e.symm)
    (le_of_not_gt fun d => ne i j d e)

omit u in
def IsCut (M : ℕ) (f : ℤ → G) (x : G) (i : ℤ) :=
  ∀ k : ℤ, k < i ↔ 5*M < P.d (f k) (f k) x

theorem cut_at (i : ℤ) : P.IsCut M f (f i) i := by
  intro k
  constructor
  · intro l
    have := (P.mark_ahead u l).2
    omega
  intro l
  by_contra! e
  have := P.mark_back u e
  omega

theorem find_cut (c : P.Coherent) (fin : P.FiniteShadows) (x : G) :
    ∃ i, P.IsCut M f x i := by
  have bound (v : ℕ → ℤ) (inj : Injective v) :
      ∃ n : ℕ, P.d (f (v n)) (f 0) x ≤ M := by
    obtain ⟨n,h⟩ := P.escape fin ((f 0)⁻¹*x) (fun n => (f 0)⁻¹*f (v n))
      (fun a b e => inj (P.marks_differ u c ((P.spin_left ..).mp e)))
    rw [← P.left (f 0) _,mul_inv_cancel_left,mul_inv_cancel_left,mul_one] at h
    exact ⟨n,h.trans u.size⟩
  obtain ⟨m,l⟩ := bound (fun n => -(n:ℤ)-1) (by intro a b e; dsimp at e; omega)
  obtain ⟨n,r⟩ := bound (fun k => (k:ℤ)) (by intro a b e; dsimp at e; omega)
  let a : ℤ := -(m:ℤ)-1
  have left : 5*M < P.d (f a) (f a) x := by
    have g := (P.mark_ahead u (show a < 0 by unfold a; omega)).2
    have q := P.tri (f a) (f a) x (f 0)
    rw [P.sym _ x (f 0)] at q
    change P.d (f a) (f 0) x ≤ M at l
    omega
  have ex : ∃ b : ℕ, P.d (f (a+b)) (f (a+b)) x ≤ 5*M := by
    refine ⟨((n:ℤ)-a).toNat,?_⟩
    rw [show a+↑((n:ℤ)-a).toNat = (n:ℤ) by unfold a; omega]
    have := P.mark_back u (show (0:ℤ) ≤ n by omega)
    have := P.tri (f n) (f n) (f 0) x
    omega
  refine ⟨a+(Nat.find ex:ℤ),fun k => ?_⟩
  constructor
  · intro lt
    by_cases e : k ≤ a
    · exact P.past_all u e left
    by_contra! p
    apply Nat.find_min ex (show (k-a).toNat < Nat.find ex by omega)
    rwa [show a+↑(k-a).toNat = k by omega]
  intro g
  exact lt_of_not_ge (fun z => (Nat.find_spec ex).not_gt (P.past_all u z g))

end
end IU1077.Spin
