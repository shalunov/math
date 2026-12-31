import CohenInternal.SingleBin
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Reading Listing.Lottery Listing.Lottery.Shift

theorem four_le_factor (m : N M) : stretch m (S 1) ≤ times (factor100 M) m := by
  rw [factor100,add_times,power_left,sixSteps]
  apply ll _ (leP _ _)
  have t (j : N M) : stretch m j ≤ stretch m (S j) := by rw [stretch_s];exact leP _ _
  exact ll (t _) (ll (t _) (ll (t _) (t _)))

theorem strict_quarter {a b : N M} (p : 0 < b)
    (g : plus (stretch (times (factor100 M) a) k) b ≤ stretch b k) :
    stretch a (S 1) < b := by
  apply (split_lt _ _).resolve_right
  intro t
  have h := strictR (stretch (times (factor100 M) a) k) p
  rw [p0] at h
  exact nlt (stretch_mono k (ll t (four_le_factor _))) (tll h g)

theorem keep_majority {a b x y z : N M} (h : z = plus x y)
    (e : x ≤ plus a b) (l : stretch a (S 1) < z) (r : stretch b (S 1) ≤ z) :
    z < plus y y := by
  have u : plus x x < z := by
    apply (split_lt _ _).resolve_right
    intro t
    have p := sum_mono (ll t (sum_mono e e)) (ll t (sum_mono e e))
    rw [add_swap a b,add_swap (plus a a) (plus b b)] at p
    have q := strictR z l
    have s := monoR (stretch a (S 1)) r
    rw [comm z (stretch a (S 1))] at q
    simp only [show (1 : N M) = S 0 from rfl,stretch_s,stretch_zero] at q s
    exact nlt p (llt s q)
  rw [h] at u ⊢
  apply (split_lt _ _).resolve_right
  intro b
  have j : y ≤ x := by
    rw [comm x y] at b
    exact drop_add b
  exact nlt (monoR _ j) u

def Fault (U X : Real M) (b n : N M) (r : Real M) := stage U 0 n r ∨ stage X b n r

theorem faultR (U X : Real M) (b n : N M) : Region M (Fault U X b n) :=
  fun r => (stageR _ _ _ r).or (stageR _ _ _ r)

theorem faultL (U X : Real M) (b n : N M) : Local n (Fault U X b n) :=
  fun _ _ a t => t.imp (stageL _ _ _ _ _ a) (stageL _ _ _ _ _ a)

theorem fault_bound (U X A : Real M) (b k n : N M) :
    amt (Fault U X b n) A k n ≤ plus (amt (stage U 0 n) A k n) (size (stage X b n) n) := by
  apply union_count (size_card (blockR (faultR _ _ _ _) _ _) _)
    (size_card (blockR (stageR _ _ _) _ _) _) (size_card (stageR _ _ _) _)
    (slice_local (blockR (stageR _ _ _) _ _) _) (slice_local (stageR _ _ _) _)
  rintro _ ⟨r,rfl,v,t|t⟩
  · exact .inl ⟨_,rfl,v,t⟩
  exact .inr ⟨_,rfl,t⟩

end CohenWords.Internal
