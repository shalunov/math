import OverPrice1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

theorem dyad_lt {n k l j : ℕ} :
    dyad n k < dyad l j ↔ n * 2^j < l * 2^k := by
  unfold dyad
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_cast

theorem dyadAdd (n k l j : ℕ) :
    dyad (n * 2^j + l * 2^k) (k + j) = dyad n k + dyad l j := by
  unfold dyad
  push_cast
  rw [pow_add]
  field_simp

theorem dyadBetween {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    ∃ n k : ℕ, 0 < n ∧ x < dyad n k ∧ dyad n k < y := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1 / (y-x)) (show (1:ℝ) < 2 by norm_num)
  have h₁ := (div_lt_iff₀ (sub_pos.mpr h)).mp hk
  let a := x * 2^k
  have t : 0 ≤ a := by unfold a; positivity
  refine ⟨⌊a⌋₊+1,k,Nat.succ_pos _,?_,?_⟩
  · unfold dyad
    rw [lt_div_iff₀ (by positivity),Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  unfold dyad
  rw [div_lt_iff₀ (by positivity),Nat.cast_add,Nat.cast_one]
  refine lt_of_le_of_lt (add_le_add (Nat.floor_le t) (le_refl (1:ℝ))) ?_
  unfold a
  linarith

structure Strict (N : Clock O) (r : S.{u}) (x : ℝ) : Prop where
  shape : ∀ z ∈ r, ∃ n k, 0 < n ∧ z.Equiv (rad N n k)
  test : ∀ n k, rad N n k ∈ r ↔ x < dyad n k

theorem Strict.eq {x : ℝ} (h : Strict N r x) (g : Strict N s x) : r.Equiv s := by
  apply PSet.Mem.ext
  intro z
  constructor
  · intro hz
    obtain ⟨n,k,_,e⟩ := h.shape _ hz
    rwa [PSet.Mem.congr_left e,g.test,← h.test,← PSet.Mem.congr_left e]
  intro hz
  obtain ⟨n,k,_,e⟩ := g.shape _ hz
  rwa [PSet.Mem.congr_left e,h.test,← g.test,← PSet.Mem.congr_left e]

theorem Strict.cut {x : ℝ} (h : Strict N r x) (hx : 0 ≤ x) : Cut N r := by
  refine ⟨h.shape,?_,?_,?_⟩
  · obtain ⟨n,k,_,u,_⟩ := dyadBetween hx (lt_add_one x)
    exact ⟨_,(h.test _ _).mpr u⟩
  · intro n k l j _ le₁ p
    exact (h.test _ _).mpr (((h.test n k).mp p).trans_le (le_of_not_gt fun u =>
      (not_lt_of_ge le₁) (dyad_lt.mp u)))
  intro n k p
  obtain ⟨l,j,hl,a,b⟩ := dyadBetween hx ((h.test n k).mp p)
  exact ⟨l,j,hl,dyad_lt.mp b,(h.test _ _).mpr a⟩

end IU1795.Ordinary.Fourth
end
