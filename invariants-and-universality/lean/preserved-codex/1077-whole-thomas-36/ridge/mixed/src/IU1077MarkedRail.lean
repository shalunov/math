import IU1077MarkedGrowth
import IU1077MarkCapture
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin.Marking
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {W : Alphabet G} {δ m : ℕ} {t : G} (A : Marking W δ m t)

def rail (a : G) : Set G := Set.range (fun i => a*A.f i)

def post (a x : G) := a*A.project (a⁻¹*x)

def lens (a x y : G) := W.d (A.post a x) (A.post a y)

theorem origin (a : G) : a ∈ A.rail a := ⟨0,by dsimp only; rw [A.seq.zero,mul_one]⟩

theorem post_mem (a x : G) : A.post a x ∈ A.rail a := ⟨_,rfl⟩

theorem rail_left (a g p : G) : g*p ∈ A.rail (g*a) ↔ p ∈ A.rail a := by
  constructor
  · rintro ⟨i,e⟩
    dsimp only at e
    rw [mul_assoc] at e
    exact ⟨_,mul_left_cancel e⟩
  rintro ⟨i,rfl⟩
  exact ⟨i,mul_assoc ..⟩

theorem post_left (g a x : G) : A.post (g*a) (g*x) = g*A.post a x := by
  rw [post,post,mul_assoc,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

theorem lens_left (g a x y : G) : A.lens (g*a) (g*x) (g*y) = A.lens a x y := by
  rw [lens,A.post_left,A.post_left,W.d_left]; rfl

theorem post_jump {a r : G} (h : r ∈ Alphabet.wheel t 1 a) (x : G) :
    A.post a (r*x) = r * A.post a x := by
  obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp h
  rw [pow_one,← map_zpow,MulAut.conj_apply,post,post,
    show a⁻¹*(a*t^k*a⁻¹*x) = t^k*(a⁻¹*x) by group,A.project_period]
  group

theorem post_gate (a x : G) {q : G} (hq : q ∈ A.rail a) :
    W.d x (A.post a x) + W.d (A.post a x) q ≤ W.d x q + 5*A.D := by
  obtain ⟨i,rfl⟩ := hq
  rw [post,W.d_left,← W.d_left a⁻¹ x (a*_),
    ← W.d_left a⁻¹ x (a*A.f i),inv_mul_cancel_left,inv_mul_cancel_left]
  exact A.project_gate _ _

theorem separated {a b p q : G} (off : b ∉ Alphabet.track t a)
    (hp : p ∈ A.rail b) (hq : q ∈ A.rail b) : A.lens a p q ≤ 6*A.D := by
  obtain ⟨i,rfl⟩ := hp
  obtain ⟨j,rfl⟩ := hq
  rw [lens,post,post,W.d_left,← mul_assoc,← mul_assoc]
  apply A.few_steps
  · exact A.P.few_marks A.seq.line A.coherent A.flat A.rigid A.seq.code off
      (A.index_cut _) (A.index_cut _)
  exact A.P.few_marks A.seq.line A.coherent A.flat A.rigid A.seq.code off
    (A.index_cut _) (A.index_cut _)

end
end IU1077.Spin.Marking
