module
public import SKColdCurrentTraceBound

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SKCold.Current

variable {E : Type} [Fintype E] {r : ℕ}

def physicalScore (orbit : E → Orbit r) (line : ℤ × ℕ → ℕ) (circle : E → ℕ)
    (s : TraceState E (ZMod r)) (e : E) :=
  line (physicalKey orbit (s,e,0)) + circle e

def physicalLog (orbit : E → Orbit r) (line : ℤ × ℕ → ℕ) (circle : E → ℕ) :=
  logged (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) (physicalScore orbit line circle)
    (Fintype.card E) (⟨⟨{0},univ⟩,fun _ => []⟩ : TraceState E (ZMod r))

/-- The exact integer-line/cycle exploration using original current counts, not
a supplied edge-reachability witness. -/
theorem physicalLog_reaches (orbit : E → Orbit r) (line : ℤ × ℕ → ℕ) (circle : E → ℕ)
    {b : ZMod r} (hB : parity (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit)
      (fun e => (circle e : Parity)) = endpointParity 0 b) :
    LabelWalk (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) 0
      ((physicalLog orbit line circle).1.route b) b := by
  obtain ⟨p,hp,hw⟩ := logged_root_source_reach (Orbit.start ∘ orbit)
    (Orbit.finish ∘ orbit) circle hB (physicalScore orbit line circle)
    (fun _ _ => Nat.le_add_left _ _)
  exact hp ▸ hw

/-- Preservation of the matched sum on every lifted edge actually queried
is sufficient for exact line/circle physical replay, with no hypothesis on
unqueried original currents. -/
theorem physicalLog_from_tested_sums (orbit : E → Orbit r)
    (line line' : ℤ × ℕ → ℕ) (circle circle' : E → ℕ)
    (hmatch : ∀ q∈(physicalLog orbit line circle).2,
      line' (physicalKey orbit q)+circle' q.2.1=q.2.2) :
    physicalLog orbit line' circle'=physicalLog orbit line circle := by
  unfold physicalLog at hmatch ⊢
  exact logged_congr_queries _ _ hmatch

theorem physicalLog_bounds [NeZero r] (orbit : E → Orbit r) (line : ℤ × ℕ → ℕ)
    (circle : E → ℕ) {D : ℕ} (hD : ∀ e,(orbit e).displacement≤D)
    {q : TestLog E (ZMod r)} (hq : q∈(physicalLog orbit line circle).2) :
    |(physicalKey orbit q).1|≤(r:ℤ)*(D:ℤ) ∧
      |(physicalKey orbit q).1+((physicalKey orbit q).2:ℤ)|≤(r:ℤ)*(D:ℤ) :=
  physical_key_window hD _ _ hq

end SKCold.Current
end

#print axioms SKCold.Current.physicalLog_reaches
#print axioms SKCold.Current.physicalLog_from_tested_sums
#print axioms SKCold.Current.physicalLog_bounds
