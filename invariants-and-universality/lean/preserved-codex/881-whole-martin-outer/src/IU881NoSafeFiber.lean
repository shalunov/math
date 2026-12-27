import IU881CoverLimit
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus
open IU821FO (Level extend InCyl Cyl cyl_eq own)
variable {β r s : Nat} {u v : N M}
open IU821FO (cylD)
open IU821FO (agreeCyl unword unword_cyl)
variable {objs : N M → M.obj} {meas : M.obj → M.obj}
variable {Φ : N M → Real M → M.obj}
variable {s₁ s₂ s₃ s₄ δ ε : SR M} {Ψ : N M → Real M → M.obj}
variable {J K L₁ L₂ : N M → SR M}
variable {r₁ r₂ : SR M}
variable {Z₁ Z₂ : N M → Real M → M.obj}
variable {R₁ : N M → N M → Real M → M.obj}

theorem safe_null (ad : AD M) (e : M.mem E (ActualBorel M)) (s : safeOn d z k E)
    (b : Fair M (fun x => ¬M.mem x.v E)) : IU823FO.read M (atLaw d z) E = M.empty := by
  have g := at_probability d ad z
  apply (mass_zero g e).mp
  apply le_antisymm _ (cutVal_nonnegative _)
  by_contra u
  obtain ⟨x,h,r⟩ := weight_witness g e (lt_of_not_ge u) k
  obtain ⟨i,p⟩ := density_small zero_le_one r
  rw [_root_.one_mul] at p
  have a := density_pos i
  obtain ⟨n,q⟩ := density_small (show (0 : SR M) ≤ 2 by grind only)
    (mul_pos (mul_pos a a) (density_pos (digitDepth k)))
  obtain ⟨O,w,t⟩ := b n
  apply p.not_ge
  refine visible_limit (a:=digit x k) (n:=n) (O:=O) g e
    (fun y v => t y (fun b => b v)) a.le ?_
  intro j
  have l := visible_control d ad e s h w j
  by_contra v
  have m := mul_le_mul_of_nonneg_right (mul_self_le_mul_self a.le (le_of_not_ge v))
    (step_nonnegative (digitDepth k))
  exact q.not_ge (m.trans l)

theorem fiber_fair (e : ∀ x : Real M, M.mem x.v E → observes d x = z ∧ M.mem x.v (liveTape d)) :
    Fair M (fun x => ¬M.mem x.v E) := by
  apply (d.e.2.2.2.1 z).mono
  intro x u t
  obtain ⟨v,q⟩ := e x t
  have a : IU821FO.Region M (fun x => ∃ i, live M d.G d.B i x) :=
    tape_ex (F:=live M d.G d.B) (fun i w => liveD' _ _ i w)
  have r := firstLive_spec ((tapeSet_real a _).mp q)
  apply u _ r.1
  rw [← observation_first r]
  change TLe (observes d x) z
  rw [v]; exact TLe.refl _

def safeTail (z : Real M) (k : N M) (x : Real M) := ∀ i, k ≤ i → 1 ≤ room d z k x i

theorem safeV (z : Real M) (u : Num A i) (w : RV A y) :
    D A (fun t => safeTail d z (i t) (y t)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  exact (u.up.le j).imp ((SV.const 1).le ((SV.const 2).sub ((SV.const 8).mul
    ((runningV d z w.up j).sub (runningV d z w.up u.up)))))

theorem safe_test (z : Real M) (k : N M) : BTest M (safeTail d z k) := by
  let P := fun i x => k ≤ i → 1 ≤ room d z k x i
  have t : tapeSequence M P := fun u v => ((Num.const _).le u).imp ((SV.const 1).le (roomV d z k v u))
  apply test_all t
  intro i
  have r : IU821FO.Region M (P i) := fun v => t (Num.const _) v
  refine ⟨r,clopen_is_borel ⟨fun _ h => ((tapeSet_mem r _).mp h).1,digitDepth i,?_⟩⟩
  intro x y e
  rw [tapeSet_real r,tapeSet_real r]
  have g : digit x i = digit y i := cyl_eq e
  by_cases w : k ≤ i
  · have v : room d z k x i = room d z k y i := by
      unfold room
      rw [running_local d z g (refl _),running_local d z g w]
    simp only [P,v]
  simp [P,w]

theorem safety_impossible (ad : AD M) (h : fullEvent M (atLaw d z) E)
    (v : ∀ x : Real M, M.mem x.v E → observes d x = z ∧ M.mem x.v (liveTape d))
    (s : ∀ x : Real M, M.mem x.v E → ∃ i, safeTail d z i x) : False := by
  let R := fun k x => M.mem (Real.v x) E ∧ safeTail d z k x
  have t : tapeSequence M R := fun i w => (w.v.mem (V.const E)).and (safeV d z i w)
  have b (k) : zeroEvent M (atLaw d z) (R k) := by
    have q := (test_mem h.1).conj (safe_test d z k)
    refine ⟨q.borel,safe_null d ad q.borel (k:=k) (fun x u => ((tapeSet_real q.code x).mp u).2)
      (fiber_fair d (z:=z) (fun x u => v x ((tapeSet_real q.code x).mp u).1))⟩
  have g := at_probability d ad z
  have q := zero_family g t b
  have w := no_mass g q.1 h.1 (by
    intro a r
    obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp h.1).1 _ r)
    obtain ⟨i,f⟩ := s x r
    exact (tapeSet_real (tape_ex (F:=R) t) x).mpr ⟨i,r,f⟩) q.2
  have l := congrArg (cutVal M) w
  rw [h.2,cv_one,cv_zero] at l
  exact one_ne_zero l
end IU881.Freeze.Block.Fourier
