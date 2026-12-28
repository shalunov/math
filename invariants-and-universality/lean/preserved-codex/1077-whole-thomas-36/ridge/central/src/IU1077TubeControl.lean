import IU1077LiftedWind
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G E : Type} [Group G] [Group E] {K : ℕ}

open scoped Pointwise
variable (S : Spin E K) (π : E →* G) (W : Alphabet G)
variable (onto : Surjective π)
  (small : ∀ a x y, π y ∈ W.letters → S.d a x (x*y) ≤ S.e)
  (zero : ∀ a x y, π x = π y → S.d a x y = 0)
include onto small zero

theorem upstairs_control (n : ℕ) :
    S.Wide (S.upstairs π W n) ∧ S.Shallow (S.upstairs π W n) (tube π W (S.upstairs π W n) n) 16 := by
  induction n with
  | zero =>
    rw [upstairs]
    refine ⟨fun g hg ne => (ne (mem_bot.mp hg)).elim,?_⟩
    have k {x} (hx : x ∈ tube π W ⊥ 0) : π x = 1 := by
      obtain ⟨g,hg,z,hz,rfl⟩ := hx
      dsimp only
      rw [mem_bot.mp hg,one_mul]
      change π z ∈ W.ball 0 at hz
      rwa [Alphabet.ball,pow_zero,Set.mem_one] at hz
    intro a _ x hx y hy
    rw [zero a x y ((k hx).trans (k hy).symm)]
    omega
  | succ n ih =>
    let H := S.upstairs π W n
    let Y := tube π W H (n+1)
    let M := S.extend H Y
    have s : Stable H Y := tube_stable ..
    have l := S.tube_grow π W onto small ih.2
    refine ⟨S.preserve_wide s l (tube_one ..) ih.1,?_⟩
    rintro a ha _ ⟨g,hg,x,hx,rfl⟩ _ ⟨f,hf,y,hy,rfl⟩
    have h : g⁻¹*f ∈ M := M.mul_mem (M.inv_mem hg) hf
    obtain ⟨i,t⟩ := S.reduced_word s h
    have by' : y ∈ Y := tube_base π W H hy
    have bx : x ∈ Y := tube_base π W H hx
    have e := S.external s l t by' (S.shift_out (M.inv_mem hg) ha)
      (S.inside _ bx) (fun _ _ => S.inside _ bx)
    rw [← S.left g⁻¹ a (g*x) (f*y),inv_mul_cancel_left,← mul_assoc]
    exact e

theorem upstairs_contains (a : E) {r : E} (hr : r ∈ S.R a) :
    ∃ n, r ∈ S.upstairs π W n := by
  obtain ⟨n,hn⟩ := W.exhaust (π r)
  refine ⟨n,?_⟩
  by_cases e : r = 1
  · rw [e]; exact one_mem _
  by_contra t
  have q := (S.upstairs_control π W onto small zero n).2
    (fun h : S.R a ≤ S.upstairs π W n => t (h hr)) (tube_one π W _ n) (tube_base π W _ hn)
  have p := S.large hr e 1
  rw [mul_one] at p
  omega

theorem projection_faithful {r : E} (hr : r ∈ S.R 1) {x : E}
    (hx : x ∈ normalClosure ({r} : Set E)) (e : π x = 1) : x = 1 := by
  have le : normalClosure ({r} : Set E) ≤ ⨆ n, S.upstairs π W n := by
    apply (closure_le _).mpr
    intro u hu
    obtain ⟨v,hv,cv⟩ := Group.mem_conjugatesOfSet_iff.mp hu
    obtain ⟨g,rfl⟩ := isConj_iff.mp cv
    rw [show v = r from hv]
    obtain ⟨n,hn⟩ := S.upstairs_contains π W onto small zero _ (S.moved g hr)
    exact (le_iSup (S.upstairs π W) n) hn
  obtain ⟨n,hn⟩ := (mem_iSup_of_directed (S.upstairs_mono π W).directed_le).mp (le hx)
  by_contra nx
  obtain ⟨a,h⟩ := (S.upstairs_control π W onto small zero n).1 x hn nx
  rw [zero _ _ _ ((map_one π).trans e.symm)] at h
  omega

end
end IU1077.Spin
