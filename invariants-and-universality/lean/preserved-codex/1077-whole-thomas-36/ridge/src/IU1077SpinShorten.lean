import IU1077FirstRadius
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {K : ℕ} (P : Spin G K)

/-- A nontrivial kernel element is detected by an axis, and a
single rotation on that same axis reduces the projected gap to a
uniform constant independent of the filling exponent. -/
def Cut (g : G) := ∃ a r, r ∈ P.R a ∧ K < P.d a 1 g ∧ P.d a r g ≤ 24*P.e

theorem cut_step {H : Subgroup G} {Y : Set G}
    (s : Stable H Y) (l : P.Shallow H Y 18) (h1 : (1:G) ∈ Y)
    {g : G} (hg : g ∈ P.extend H Y) (newg : g ∉ H) : P.Cut g := by
  obtain ⟨i,t⟩ := P.reduced_word s hg
  cases t with
  | old h => exact (newg h).elim
  | @step a r i u v hr n diff tail =>
    have hu : P.Near Y a u := by
      cases i with
      | none => cases tail with | old h =>
          have e := s h h1
          rw [mul_one] at e
          exact P.inside _ e
      | some b =>
        have ne := diff b rfl
        have z := P.pivot s l tail h1 b rfl a (P.near_visible v ne.symm)
        rw [mul_one,P.sym b] at z
        have w := P.apart ne u (by omega)
        exact P.neighbor (P.head_visible tail) ne (by omega)
    have wide := P.push_far l v hr n (P.inside _ h1) hu
    refine ⟨a,r,hr,by omega,?_⟩
    have e := P.turn hr 1 u
    rw [mul_one] at e
    have := P.near_le l v.1 (P.inside _ h1) hu
    omega

theorem cut_kernel (W : Alphabet G) (b : P.LocalBound W) (S : Set G) (hs : S ⊆ P.R 1)
    {g : G} (hg : g ∈ normalClosure S) (ne : g ≠ 1) : P.Cut g := by
  have ex : ∃ n, g ∈ P.wind W n := by
    apply (mem_iSup_of_directed (P.wind_mono W).directed_le).mp
    apply (show normalClosure S ≤ ⨆ n, P.wind W n from ?_) hg
    apply (closure_le _).mpr
    intro z hz
    obtain ⟨v,hv,cv⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    obtain ⟨a,rfl⟩ := isConj_iff.mp cv
    obtain ⟨n,hn⟩ := P.absorbs W b _ (P.moved a (hs hv))
    exact (le_iSup (P.wind W) n) hn
  have m := Nat.find_spec ex
  cases eq : Nat.find ex with
  | zero =>
    rw [eq,wind] at m
    exact (ne (mem_bot.mp m)).elim
  | succ n =>
    rw [eq] at m
    exact P.cut_step (field_stable ..) (P.field_succ W b (P.wind_control W b n).2)
      (field_one ..) m (Nat.find_min ex (show n < Nat.find ex by omega))

end
end IU1077.Spin
