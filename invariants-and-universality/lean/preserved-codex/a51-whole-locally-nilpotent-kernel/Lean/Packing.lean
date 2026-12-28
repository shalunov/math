module

public import Rect

/-!
A bounded number of translates covers the large product. The packing
argument counts group elements, so coincidences of coordinate words and
coincidences on nonfree orbits are both harmless.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box

open Classical Set
open scoped Pointwise

variable {G I : Type*} [Group G] {D S : Set G} {d k a n : ℕ}
    {m : Scheme G d} {w : Width d} {x : Vec d}

theorem translates (h : D.Finite) {T : Set I} (b : AtMost T n)
    (v : G → I) (small : ∀ g ∈ S, v g ∈ T)
    (cover : ∀ g ∈ S, ∀ r ∈ S, v g = v r → g⁻¹*r ∈ D) :
    S.ncard ≤ D.ncard * n := by
  have ex (i : I) : ∃ g, (∃ r ∈ S, v r = i) → g ∈ S ∧ v g = i := by
    by_cases e : ∃ r ∈ S, v r = i
    · obtain ⟨r,w,p⟩ := e
      exact ⟨r,fun _ => ⟨w,p⟩⟩
    exact ⟨1,fun p => (e p).elim⟩
  choose g u using ex
  let f (r) := ((g (v r))⁻¹*r,v r)
  have map : MapsTo f S (D ×ˢ T) := by
    intro r hr
    obtain ⟨z,e⟩ := u _ ⟨r,hr,rfl⟩
    exact ⟨cover _ z _ hr e,small _ hr⟩
  have inj : InjOn f S := by
    intro x _ y _ e
    obtain ⟨t,l⟩ := Prod.mk.inj e
    rw [l] at t
    exact mul_left_cancel t
  exact (ncard_le_ncard_of_injOn _ map inj (h.prod b.1)).trans
    (ncard_prod.le.trans (Nat.mul_le_mul_left _ b.2))

def Spaced (w : Width d) (k : ℕ) :=
  ∀ i, ∃ a : ℕ, 2 ≤ a ∧ Past w i a ∧ 2*a^k ≤ w i

def half (w : Width d) : Width d := fun i => w i / 2

theorem Spaced.pos (h : Spaced w k) (i) : 0 < half w i := by
  obtain ⟨a,t,_,b⟩ := h i
  have : 0 < a^k := by positivity
  unfold half
  omega

theorem Spaced.prior (h : Spaced w k) (i) :
    ∃ a : ℕ, 2 ≤ a ∧ Past w i a ∧ a^k ≤ half w i := by
  obtain ⟨a,t,p,b⟩ := h i
  exact ⟨a,t,p,by unfold half; omega⟩

theorem Spaced.bound (h : Spaced w k) (p : Cost w 31 n x) (e : n ≤ k) :
    Size 96 (site (half w) x) := by
  intro i
  obtain ⟨a,t,u,l⟩ := h.prior i
  have m := h.pos i
  have b := p i a t u
  have v := (power_up t e).trans l
  have z : w i ≤ 3*half w i := by unfold half at *; omega
  have up : (x i).natAbs ≤ 96 * half w i := by omega
  have d : 0 < (half w i : ℤ) := by omega
  have lower := (Int.le_ediv_iff_mul_le d).mpr (show (-96:ℤ)*half w i ≤ x i by omega)
  have higher := (Int.ediv_le_iff_le_mul d).mpr
    (show x i < (96:ℤ)*half w i + half w i by omega)
  unfold site
  omega

def packing (d : ℕ) := (2*96+1)^d

theorem Scheme.pack (m : Scheme G d) :
    ∃ k : ℕ, ∀ w : Width d, Spaced w k →
      (rect m w ^ 31).ncard ≤ (rect m w).ncard * packing d := by
  obtain ⟨_,h⟩ := estimate m
  obtain ⟨n,p⟩ := h.cost 31
  obtain ⟨r,_,b⟩ := h.diffBound
  obtain ⟨l,q⟩ := ((((Controlled.const 31).mul .id).add (Controlled.id.power n)).power r)
  refine ⟨max n l,fun w t => ?_⟩
  choose! f a u using p w
  refine translates (rectTest m w).fin (size_bound d 96) (fun g => site (half w) (f g))
    (fun g hg => t.bound (u g hg) (le_max_left _ _)) ?_
  intro g hg y hy same
  have mem : Fits w (diff m (f g) (f y)) := by
    intro i
    obtain ⟨s,hs,v,c⟩ := t.prior i
    have v₁ := (u g hg).prior hs v
    have v₂ := (u y hy).prior hs v
    have err := (b _ (by omega) _ _ _ v₁ v₂).1
    have upp : (31*s+s^n)^r ≤ half w i :=
      (q s hs).trans ((power_up hs (le_max_right _ _)).trans c)
    have step : Near 0 (site (half w) (f y)) (site (half w) (f g)) :=
      by rw [same]; exact .refl _ _
    have e := fromSite (t.pos i) (step i)
    rw [zero_add,one_mul] at e
    unfold half at upp e
    omega
  have z := fitMem m mem
  rwa [diff_eval,a g hg,a y hy] at z

end Weiss.Box
