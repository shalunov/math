import CohenInternal.CategoryLocal
import RR.ModelInner
import RR.ModelAmplify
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

def sixSteps (M : Model.{u}) : N M := S (S (S (S (S 1))))
def factor100 (M : Model.{u}) :=
  plus (pow (sixSteps M)) (plus (pow (S (S (S (S 1))))) (pow (S 1)))

/-- Unfolded target of FirstJump.Internal.Shifted.dense_cylinder. -/
def Relative99 (P : Real M → Prop) (w : N M) :=
  ∃ U k, (∀ x, Agree (sample w) x (lo w) → ¬OpenAt U 0 x → P x) ∧
    ∀ n, lo w ≤ n →
      plus (stretch (times (factor100 M) (amt (stage U 0 n) (sample w) (lo w) n)) k)
        (amt universeSet (sample w) (lo w) n) ≤
      stretch (amt universeSet (sample w) (lo w) n) k

theorem double_le_factor (m : N M) : plus m m ≤ times (factor100 M) m := by
  rw [factor100,add_times,power_left,sixSteps]
  apply ll _ (leP _ _)
  have t (j : N M) : stretch m j ≤ stretch m (S j) := by rw [stretch_s];exact leP _ _
  have v : stretch m 1 = plus m m := by
    rw [show (1:N M) = S 0 from rfl,stretch_s,stretch_zero]
  rw [← v]
  exact ll (t _) (ll (t _) (ll (t _) (ll (t _) (t _))))

theorem relative_clip (h : k ≤ n) (A : Real M) :
    stretch (amt universeSet A k n) k ≤ pow n := by
  obtain ⟨v,rfl⟩ := apart h
  have b : size (onBlock universeSet A k) k ≤ 1 := by
    have t := Card.one (P:=fun x => x = Cyl A k) (a:=Cyl A k) (fun _ => Iff.rfl)
    apply (size_card (blockR (univR M) A k) k).subset t
    rintro _ ⟨x,rfl,y,_⟩
    exact (cyl_eq y).symm
  rw [amt,size_scale (blockR (univR M) A k) (blockL (univL k) _ (refl _)),stretch_swap,
    pow,stretch_assoc]
  exact stretch_mono _ (stretch_mono _ b)

theorem half_fraction (U : Real M) (w k : N M)
    (g : plus (stretch (times (factor100 M) (amt (stage U 0 n) (sample w) (lo w) n)) k)
        (amt universeSet (sample w) (lo w) n) ≤
      stretch (amt universeSet (sample w) (lo w) n) k)
    (l : lo w ≤ n) : stretch (amt (stage U 0 n) (sample w) (lo w) n) (S (lo w)) ≤ pow n := by
  have u := cancel_stretch (ll (leP _ _) g)
  have y := stretch_mono (lo w) (ll (double_le_factor _) u)
  rw [stretch_s,← stretch_add]
  exact ll y (relative_clip l _)

end CohenWords.Internal
