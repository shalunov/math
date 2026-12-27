import IU11122RationalInterval

set_option maxHeartbeats 6500000
set_option maxRecDepth 3000
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j x b μ d S c F ν e t : V.obj}
variable {A B C D : N V}
variable (P : BinaryPushforward V j x b μ d S c F ν)
include P

/-- The same event and its preimage under F. Both are empty exactly
at zero width. Zero is excluded. One is included exactly when the
right endpoint is one and the left endpoint is strictly smaller. -/
theorem rational_interval_pullback (a h D : N V) (pD : 0 < D) (top : a+h ≤ D) :
    ∃ e t, V.mem e c ∧
      (∀ y, V.mem y e ↔ V.mem y S ∧ V.mem (plusQ a D) y ∧ ¬ V.mem (plusQ (a+h) D) y) ∧
      V.mem t b ∧ Pre V.toSets x F e t ∧ V.app ν e = V.app μ t ∧
      Weight h D (V.app ν e) ∧ Weight h D (V.app μ t) ∧
      (e = V.empty ↔ h = 0) ∧ (t = V.empty ↔ h = 0) ∧
      (∀ y, ZeroCut V y → ¬ V.mem y e) ∧
      (∀ y, V.mem y S → Principal V (plusQ 1 1) y →
        (V.mem y e ↔ a < D ∧ a+h = D)) := by
  obtain ⟨e,me,he,we⟩ := rational_half_open P a h D pD top
  obtain ⟨t,mt,pre⟩ := P.measurable.2 _ me
  have eq := P.push _ _ me mt pre
  have wt : Weight h D (V.app μ t) := eq ▸ we
  have empty (h0 : h = 0) : e = V.empty := by
    apply V.laws.ext
    intro y
    rw [he y,h0,add_zero]
    exact iff_of_false (fun m => m.2.2 m.2.1) (V.laws.empty_spec y)
  have zero (z : V.app ν e = V.empty) : h = 0 := by
    exact ((N.nonneg h).eq_or_lt.resolve_right (fun l => weight_pos l pD we z)).symm
  refine ⟨e,t,me,he,mt,pre,eq,we,wt,⟨?_,empty⟩,⟨?_,?_⟩,?_,?_⟩
  · intro he0
    exact zero (by rw [he0]; exact P.prob.2.2.2.1)
  · intro ht0
    exact zero (by rw [eq,ht0]; exact P.product.2.2.2.1.2.2.2.1)
  · intro h0
    apply V.laws.ext
    intro u
    rw [pre u,empty h0]
    exact iff_of_false (fun m => V.laws.empty_spec _ m.2) (V.laws.empty_spec u)
  · exact fun y hz m => zero_plus hz a pD ((he y).mp m).2.1
  intro y my hy
  rw [he y,and_iff_right my,hy _,hy _,lessQ_pp pD N.one_pos,lessQ_pp pD N.one_pos,
    mul_one,one_mul,mul_one]
  exact and_congr_right fun _ => ⟨fun n => le_antisymm top (le_of_not_gt n),fun l => l.not_lt⟩

omit P in
/-- A single binary pushforward for all internally indexed rational intervals. -/
theorem binary_rational_intervals (V : ZFCModel.{0}) :
    ∃ j x b μ d S c F ν, BinaryPushforward V j x b μ d S c F ν ∧
      ∀ a h D : N V, 0 < D → a+h ≤ D →
        ∃ e, V.mem e c ∧
          (∀ y, V.mem y e ↔ V.mem y S ∧ V.mem (plusQ a D) y ∧ ¬ V.mem (plusQ (a+h) D) y) ∧
          Weight h D (V.app ν e) := by
  obtain ⟨j,x,b,μ,d,S,c,F,ν,proof⟩ := binary_dyadic_pushforward V
  exact ⟨j,x,b,μ,d,S,c,F,ν,proof,rational_half_open proof⟩

end
end IU11122
