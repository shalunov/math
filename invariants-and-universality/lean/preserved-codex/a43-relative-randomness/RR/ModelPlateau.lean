import RR.ModelAffineDistance
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Energy
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Radius Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {P Q : N M → Prop} {a b c d x y z w k n h t : N M} {f g : Fn M}
variable {C U : N M → N M → Prop} {m j₀ l r : N M}

open OpenMass

theorem comparison_cap {i : N M} (u : Brackets f) (c : Rounding.Close f w j₀)
    (v : BoundAt (record f) i 1 a t) (y : BoundAt (record (rational w)) i 0 b t) :
    stretch a j₀ ≤ plus (stretch b j₀) (pow (plus (lo i) (plus (Chart.exponent i) t))) := by
  obtain ⟨n,l⟩ := (lower_at u i a t).mp v
  obtain ⟨gap,le⟩ := credit_gap c i n
  have a₀ := stretch_mono j₀ (stretch_mono (lo w) (.inr l))
  have b₀ := stretch_mono j₀ (stretch_mono n (atom_upper y))
  rw [stretch_add,stretch_add,stretch_swap _ t (lo w),stretch_swap _ t j₀,stretch_swap _ t (lo w),
    stretch_swap _ t j₀] at a₀
  rw [stretch_add,stretch_add,stretch_swap _ t n,stretch_swap _ t j₀,stretch_swap _ t n,
    stretch_swap _ t j₀,stretch_swap b (lo w)] at b₀
  have h := stretch_mono t gap
  rw [stretch_add] at h
  have g := ll (monoL _ (stretch_mono t (stretch_mono j₀ le))) (ll a₀ (ll h (monoL _ b₀)))
  rw [add_assoc] at g
  have r := drop_add g
  apply cancel_stretch (n:=plus n (lo w))
  rw [stretch_add,stretch_swap a,stretch_swap b,stretch_assoc a n,stretch_assoc b n,
    pow,← stretch_assoc 1,comm _ (plus n (lo w)),← add_assoc,← add_assoc]
  rw [pow,← stretch_assoc 1] at r
  exact r

/-- Every rational strictly below one lies below the clipped tent at
a rounded atom. All coordinates, including the tail, are covered. -/
theorem plateau (u : Brackets f) (c : Rounding.Close f w j₀)
    (h₀ : x < pow n) : UnderBump (record f) (record (rational w)) j₀ n x := by
  refine ⟨h₀,fun i a b t v y => ?_⟩
  let k := plus (lo i) (plus (Chart.exponent i) t)
  have d := stretch_mono n (comparison_cap u c v y)
  rw [stretch_add,← stretch_assoc a,← stretch_assoc b] at d
  have g : stretch x k < stretch (pow k) n := by
    rw [scaled_pow]
    exact stretch_lt k h₀
  apply llt (monoL _ d)
  have e : pow (plus (OpenMass.weight i t) n) = ev (stretch (pow k) n) := by
    rw [OpenMass.weight,sp,sp,Representation.pow_step,pow,stretch_assoc 1 _ n]
    rfl
  rw [add_assoc,e]
  exact strictR _ (strictR _ g)

def mask_value (f : Fn M) (j t w : N M) :=
  if Rounding.Close f w j then pow t else 0

theorem mask_value_in (v : Inside f) (j t : N M) : Inside (mask_value f j t) :=
  graph_exists (Num.cond (Rounding.closeD v (Num.norm (V.root M)) j) (Num.const _) (Num.const _))

theorem value_below (u : Brackets f) (h₀ : x < mask_value f j₀ t w) :
    UnderBump (record f) (record (rational w)) j₀ t x := by
  unfold mask_value at h₀
  split at h₀
  · exact plateau u (by assumption) h₀
  exact (lt0 _ h₀).elim

end RR.Internal.Energy
