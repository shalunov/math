import IU1077SpinExternal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {K : ℕ} (P : Spin G K)

open scoped Pointwise
variable (W : Alphabet G)

def fieldAt (H : Subgroup G) (n : ℕ) : Set G := (H : Set G) * W.ball n

theorem field_stable (H : Subgroup G) (n) : Stable H (fieldAt W H n) := by
  rintro g hg _ ⟨u,hu,v,hv,rfl⟩
  exact ⟨g*u,H.mul_mem hg hu,v,hv,mul_assoc ..⟩

theorem base_field (H : Subgroup G) (n) : W.ball n ⊆ fieldAt W H n :=
  fun x hx => ⟨1,H.one_mem,x,hx,one_mul _⟩

theorem field_one (H : Subgroup G) (n) : (1 : G) ∈ fieldAt W H n :=
  base_field W H n (W.mono (Nat.zero_le n) (by rw [Alphabet.ball,pow_zero]; exact Set.mem_one.mpr rfl))

def LocalBound : Prop := ∀ a x, ∀ t ∈ W.letters, P.d a x (x*t) ≤ P.e

theorem field_succ {H : Subgroup G} {n : ℕ} (b : P.LocalBound W)
    (l : P.Shallow H (fieldAt W H n) 16) :
    P.Shallow H (fieldAt W H (n+1)) 18 := by
  have f : fieldAt W H (n+1) = fieldAt W H n * W.letters := by
    rw [fieldAt,fieldAt,Alphabet.ball,Alphabet.ball,pow_succ,mul_assoc]
  rw [f]
  rintro a ha _ ⟨x,hx,t,ht,rfl⟩ _ ⟨y,hy,u,hu,rfl⟩
  change P.d a (x*t) (y*u) ≤ 18*P.e
  have := l ha hx hy
  have := b a x t ht
  have := b a y u hu
  have p := P.tri a (x*t) x y
  rw [P.sym a (x*t) x] at p
  have := P.tri a (x*t) y (y*u)
  omega

theorem next_field {H : Subgroup G} {n : ℕ}
    (l : P.Shallow H (fieldAt W H n) 18) :
    let M := P.extend H (fieldAt W H n)
    P.Shallow M (fieldAt W M n) 16 := by
  let Y := fieldAt W H n
  let M := P.extend H Y
  dsimp only
  rintro a ha _ ⟨g,hg,x,hx,rfl⟩ _ ⟨f,hf,y,hy,rfl⟩
  have h : g⁻¹*f ∈ M := M.mul_mem (M.inv_mem hg) hf
  obtain ⟨i,t⟩ := P.reduced_word (field_stable W H n) h
  have e := P.external (field_stable W H n) l t (base_field W H n hy)
    (P.shift_out (M.inv_mem hg) ha) (P.inside _ (base_field W H n hx))
    (fun _ _ => P.inside _ (base_field W H n hx))
  rw [← P.left g⁻¹ a (g*x) (f*y),inv_mul_cancel_left,← mul_assoc]
  exact e

def wind : ℕ → Subgroup G
  | 0 => ⊥
  | n+1 => P.extend (wind n) (fieldAt W (wind n) (n+1))

theorem wind_mono : Monotone (P.wind W) :=
  monotone_nat_of_le_succ (fun _ => P.part _ _)

theorem wind_control (b : P.LocalBound W) (n) :
    P.Wide (P.wind W n) ∧ P.Shallow (P.wind W n) (fieldAt W (P.wind W n) n) 16 := by
  induction n with
  | zero =>
    rw [wind]
    refine ⟨fun g hg ne => (ne (mem_bot.mp hg)).elim,?_⟩
    have f : fieldAt W ⊥ 0 = {1} := by rw [fieldAt,Alphabet.ball,pow_zero,mul_one]; rfl
    rw [f]
    rintro a _ _ (rfl : _ = 1) _ (rfl : _ = 1)
    rw [P.zero]; omega
  | succ n ih =>
    have l := P.field_succ W b ih.2
    exact ⟨P.preserve_wide (field_stable ..) l (field_one ..) ih.1,P.next_field W l⟩

end
end IU1077.Spin
