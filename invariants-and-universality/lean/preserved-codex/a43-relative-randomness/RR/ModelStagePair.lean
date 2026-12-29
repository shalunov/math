import RR.ModelPairSplit
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M} {r : Rays M}

local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩
local instance : Std.Associative (@times M) := ⟨fun a b c => (Grid.chain a b c).symm⟩
local instance : Std.Commutative (@times M) := ⟨times_comm⟩
variable {U W₁ : Real M → N M}

open Reading Path
variable {B V₀ a₀ : Real M} {b d h C w l : N M} {I K : Γ → N M} {X Z : Γ → Real M}

open Trial
variable {α β γ δ ε ι : Fn M} {p q R : Op M} {g : Real M → Real M}

variable {J : Bi M} {G : Real M → Prop} {t v : N M}

variable {E A₀ : Real M} {o : N M}

def stripe (E A₀ : Real M) (o j : N M) (z : Real M) :=
  stage E 0 (ev j) z ∨ stage A₀ o (ev j) z

theorem stripeD (E A₀ : Real M) (o : N M) (j : Num A I) (z : RV A Z) :
    D A (fun t => stripe E A₀ o (I t) (Z t)) :=
  (stageD (RV.const _) (Num.const _) (j.add j) z).or
    (stageD (RV.const _) (Num.const _) (j.add j) z)

theorem stripeR (E A₀ : Real M) (o j : N M) : Region M (stripe E A₀ o j) :=
  fun x => stripeD _ _ _ (Num.const _) x

theorem stripeL (E A₀ : Real M) (o j : N M) : Local (ev j) (stripe E A₀ o j) :=
  fun _ _ h p => p.imp (stageL _ _ _ _ _ h) (stageL _ _ _ _ _ h)

theorem stripe_up (a : j ≤ k) (b : stripe E A₀ o j x) : stripe E A₀ o k x :=
  b.imp (stage_mono (sum_mono a a) _) (stage_mono (sum_mono a a) _)

theorem stripe_hit (e : OpenAt E 0 x ∨ OpenAt A₀ o x) : ∃ j, stripe E A₀ o j x := by
  rcases e with h|h
  · obtain ⟨j,a⟩ := (covered _ _ _).mp h
    exact ⟨j,.inl (stage_mono (leP _ _) _ a)⟩
  obtain ⟨j,a⟩ := (covered _ _ _).mp h
  exact ⟨j,.inr (stage_mono (leP _ _) _ a)⟩

def Rectifies (B a : Real M) (m : N M) (E A₀ : Real M) (o : N M) :=
  ∀ j x y, Mark B (Cyl x j) (Cyl y j) ↔
    m ≤ j ∧ (¬Agree a x m ∨ stripe E A₀ o j (join x y))

theorem rectify (a : Real M) (m : N M) (E A₀ : Real M) (o : N M) :
    ∃ B, Rectifies B a m E A₀ o := by
  let t := Num.norm (V.root M)
  let F := fun i j => m ≤ lo i ∧ (¬Agree a (sample i) m ∨
    stripe E A₀ o (lo i) (join (sample i) (sample j)))
  obtain ⟨B,e⟩ := mark_set F (((Num.const m).le t.lo.lo).and
    (((agreeD (RV.const _) (sampleD t.lo) (Num.const _)).neg).or
      (stripeD E A₀ o t.lo.lo ((sampleD t.lo).join (sampleD t.hi)))))
  refine ⟨B,fun j x y => ?_⟩
  rw [e]
  unfold F
  rw [show lo (Cyl x j) = j from lo_tab _ _]
  have u : Agree x (sample (Cyl x j)) j := agreeCyl (sample_mem _)
  have v : Agree y (sample (Cyl y j)) j := agreeCyl (sample_mem _)
  have g := join_agree u v
  have f (t : m ≤ j) : Agree a (sample (Cyl x j)) m ↔ Agree a x m :=
    ⟨fun h i l => (h _ l).trans (u _ (tll l t)).symm,
      fun h i l => (h _ l).trans (u _ (tll l t))⟩
  constructor
  · exact fun h => ⟨h.1,h.2.imp (fun r b => r ((f h.1).mpr b))
      (stripeL _ _ _ _ _ _ (fun _ l => (g _ l).symm))⟩
  exact fun h => ⟨h.1,h.2.imp (fun r b => r ((f h.1).mp b))
    (stripeL _ _ _ _ _ _ g)⟩

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
