import IUTreeRules

/-! A test by membership of actual reversed, relabeled prewords. The parity
condition is a consequence, not part of the test. No passage to conjugacy of
infinite shift laws is asserted. -/
noncomputable section
open Function Equiv Filter Topology
namespace ToralAbC.Symbolic
open Rule Expansion Branch Feldman

namespace Saturation
variable {n D : ℕ} {s : Pos} (h : letters (shape n) = s.val)

theorem no_reverse (hd : 4 ≤ D) (w : Word Bits (n+1)) (j k : Fin (s.val*2))
    (he : ∀ i, word (D := D) h w j i = word h w k i.rev) : False := by
  let a := anchor h w (code h j).1 (code h j).2
  let t := anchor h w (code h k).1 (code h k).2
  let x := (code h j).1
  let y := (code h k).1
  have hh : translate (shape n) (D := D) a (flip x) (push x) =
      translate (shape n) t (true ^^ flip y) (push y) := by
    funext i
    rw [translate,translate,order_xor]
    exact he i
  obtain ⟨_,hb,hp⟩ := translate_inj (shape n) (by exact (by decide : 2 ≤ (8:ℕ))) hd hh
  rw [push_inj hp] at hb
  exact (by decide : ∀ z : Bool, z ≠ (true ^^ z)) _ hb

theorem test (hd : 4 ≤ D) (w : Word Bits (n+1)) (r : ℕ) (g : GroupAt w r) :
    (∀ j, ∃ k, ∀ i, word (D := D) h w k i = action w r g (word h w j i.rev)) ↔
      parity g.val = 1 := by
  constructor
  · intro hu
    by_contra hn
    let j : Fin (s.val*2) := ⟨0,Nat.mul_pos s.property (by decide)⟩
    obtain ⟨k,hk⟩ := hu j
    apply no_reverse h hd w k (move h w r g j)
    intro i
    have h0 : odd g.val = false := by simp [odd,hn]
    have hm := skew (D := D) h w r g j i.rev
    rw [h0] at hm
    exact (hk i).trans hm.symm
  · intro hp j
    refine ⟨move h w r g j,fun i => ?_⟩
    have h1 : odd g.val = true := by simp [odd,hp]
    have hm := skew (D := D) h w r g j i
    rw [h1] at hm
    exact hm
end Saturation

namespace Rule
variable {n : ℕ} {a : Angle} {s : Pos} (h : letters (shape n) = s.val)

def Reverses (F : Words Bits n a s) (w : Word Bits (n+1)) (r : ℕ) (g : GroupAt w r) :=
  ∀ j, ∃ k, ∀ i, F.letters w (i,k) =
    finCongr h (action w r g ((finCongr h).symm (F.letters w (i.rev,j))))

theorem refined_reverses (a : Angle) (past : List (Pos × Pos × Pos))
    (w : Word Bits (n+1)) (r : ℕ) (g : GroupAt w r) :
    Reverses h (refined n a s past h) w r g ↔ parity g.val = 1 := by
  rw [← Saturation.test h (Rows.blocks_ge n a) w r g]
  let p := finCongr h
  have eq (x y : Fin (letters (shape n))) :
      p x = p (action w r g (p.symm (p y))) ↔ x = action w r g y := by
    rw [p.symm_apply_apply,Equiv.apply_eq_iff_eq]
  exact forall_congr' fun j => exists_congr fun k => forall_congr' fun i =>
    eq (Saturation.word (D := Twist.blocks n a.q) h w k i)
      (Saturation.word (D := Twist.blocks n a.q) h w j i.rev)

variable (e : Tolerances)

theorem reversed_test (w : Word Bits (n+1)) (r : ℕ) (g : GroupAt w r) :
    Reverses (realized n e) (rule e n) w r g ↔ parity g.val = 1 := by
  rw [realized_rule]
  exact refined_reverses _ _ _ _ _ _

def ReversingThread (T : Trees) :=
  ∃ g : ℕ → Branch.Vector, (∀ r t, r ≤ t → rho r (g t) = g r) ∧
    ∀ r, ∀ᶠ n in atTop, ∃ z : GroupAt (cut (bits T) (n+1)) r,
      z.val = g r ∧ Reverses (realized n e) (rule e n) (cut (bits T) (n+1)) r z

theorem reverses_iff_branch (T : Trees) : ReversingThread e T ↔ HasBranch T := by
  rw [← odd_iff]
  constructor
  · rintro ⟨g,hg,hh⟩
    have ha (r : ℕ) : Level T r (g r) ∧ parity (g r) = 1 := by
      obtain ⟨n,z,hz,hr⟩ := (hh r).exists
      rw [← hz]
      exact ⟨(level_iff T r _).mpr ⟨n+1,z.property⟩,(reversed_test e _ r z).mp hr⟩
    exact ⟨g,fun r => (ha r).1,hg,fun r => (ha r).2⟩
  · rintro ⟨g,hg,hr,hp⟩
    refine ⟨g,hr,?_⟩
    intro r
    obtain ⟨N,hN⟩ := (level_iff T r _).mp (hg r)
    filter_upwards [eventually_ge_atTop N] with n hn
    let z : GroupAt (cut (bits T) (n+1)) r := ⟨g r,visible_mono T (by omega) hN⟩
    exact ⟨z,rfl,(reversed_test e _ r z).mpr (hp r)⟩

end Rule
end ToralAbC.Symbolic
