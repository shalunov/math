import IU863Sections
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 4400

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels.Walsh
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}
variable {n m l : N M}
open Masking Vote


def half (M : Model.{u}) := numeral M 32
def acc (M : Model.{u}) := numeral M 6

theorem nhalf : num (half M) = 32 := Lean.Grind.Ring.OfSemiring.toQ_ofNat 32
theorem nfull : num (ev (half M)) = 64 := by rw [ev,nadd,nhalf]; grind

theorem vol0 : volume (0 : N M) = 1 := by rw [volume,pow,stretch_zero,n1]
theorem volS (m : N M) : volume (S m) = volume m + volume m := by
  unfold volume pow; rw [stretch_s,nadd]

theorem vol10 : volume (S (S (S (S (acc M))))) = 1024 := by
  unfold acc
  simp only [numeral,volS,vol0]
  grind
theorem vol3 : volume (M:=M) (S (S (S 0))) = 8 := by
  rw [volS,volS,volS,vol0]; grind

theorem mass_bounds {P : Real M → Prop} (d : Region M P) (e : Local m P) :
    0 ≤ mass m (weight P) ∧ mass m (weight P) ≤ volume m := by
  rw [massSize d e]; exact ⟨nn _,nle.mpr (size_le d _)⟩

theorem combined (B D m n : N M)
    (g : ∀ u, 64 * costOut B m u ≤ volume m → 16 * costMiss D m n 0 u ≤ volume m)
    (d : stretch (size (Out B (ev m)) (ev m)) (S (S (S (S (acc M))))) ≤ pow (ev m)) :
    stretch (size (Miss D (ev m) n) (ev m)) (S (S (S 0))) ≤ pow (ev m) := by
  have p : ZR (costOut B m) := fun _ _ _ h => costOutD _ _ h
  have q : ZR (costMiss D m n 0) := fun _ _ _ h => costMissD _ _ (Num.const _) (Num.const _) h
  have point (u : Real M) :
      16 * costMiss D m n 0 u ≤ volume m + 1024 * costOut B m u := by
    have a : 0 ≤ costOut B m u := (mass_bounds (excludedR _ _ _) (excludedL _ _ _)).1
    have b : costMiss D m n 0 u ≤ volume m := (mass_bounds (loseR _ _ _ _ _) (loseL _ _ _ _ _)).2
    have v := vol_pos m
    by_cases h : 64 * costOut B m u ≤ volume m
    · have := g u h; grind
    grind
  have z := massLe m ((zrC 16).mul q) ((zrC (volume m)).add ((zrC 1024).mul p)) point
  rw [massMul _ q,massAdd _ (zrC _) ((zrC 1024).mul p),massC,massMul _ p,
    out_total,miss_total,← vol_sq] at z
  have u := nle.mpr d
  rw [num_stretch] at u
  change num _ * volume _ ≤ volume (ev m) at u
  rw [vol10] at u
  apply nle.mp
  rw [num_stretch]
  change num _ * volume _ ≤ volume (ev m)
  rw [vol3]
  grind
end IU863.Labels.Walsh
end
