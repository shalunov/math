import IU881RecordMoves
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
variable {T₀ : N M → Real M → Real M}

theorem children_ready (t : revealedSystem d) (w : childList M T₀)
    (s : ∀ i, coordinatePair M (T₀ i)) :
    conullAt d (fun x => ∀ i, soundInput d (T₀ i x)) := by
  obtain ⟨E,e,v⟩ := good_records d t
  let P := fun i x => ¬ M.mem (T₀ i x).v E
  have u : tapeSequence M P := fun j r => ((w j r).v.mem (V.const _)).neg
  have z (i) : zeroEvent M d.μ (P i) := by
    obtain ⟨b,f⟩ := coordinate_law d.m (U₀:=T₀ i) (fun r => w (Num.const i) r)
      (coordinate_inj (s i)) E e.1
    have y : IU821FO.Region M (fun x => M.mem (T₀ i x).v E) :=
      fun r => (w (Num.const i) r).v.mem (V.const E)
    have g : BTest M (fun x => M.mem (T₀ i x).v E) := ⟨y,b⟩
    exact avoids_full d.m g.neg ⟨b,f.trans e.2⟩ (fun x h l => l ((tapeSet_real y _).mp h))
  refine ⟨_,full_not_zero d.m (null_ex d.m u z),fun x h i => v _ ?_⟩
  rw [clopenDiff_spec,tapeSet_real (tape_ex (F:=P) u)] at h
  exact byContradiction fun l => h.2 ⟨i,l⟩

theorem small_open (ad : AD M) (p : NativeFair M μ) (e : tiny M μ E (S k)) :
    ∃ O, ModelOpen M O ∧ M.sub E O ∧ amount M μ O < density k := by
  have a := (raw_add p).unit e.1
  by_contra z
  have g : M.sub (mesh k) (IU823FO.read M μ E) := by
    apply native_open_inf ad p.1 e.1 (mesh_mem k)
    intro U q
    have b := (raw_add p).unit (actualBorel_open q.1)
    have l : density k ≤ amount M μ U := le_of_not_gt (fun t => z ⟨U,q.1,q.2,t⟩)
    have f := (from_order (step_nonnegative k) (cutVal_nonnegative _)).mpr l
    rwa [step_raw,cv_raw b] at f
  have h := subChain g e.2
  rw [← step_raw,← step_raw,from_order (step_nonnegative _) (step_nonnegative _)] at h
  have q := density_half k
  have u := density_pos k
  grind only

def smallWindow (M : Model.{u}) (μ : M.obj) (U : Real M) (k : N M) :=
  ∃ O, ModelOpen M O ∧ amount M μ O < density k ∧
    ∀ x : Real M, M.mem x.v O ↔ IU821FO.OpenAt U 0 x

theorem window_cover (ad : AD M) (p : NativeFair M μ) (e : tiny M μ E (S k)) :
    ∃ U, smallWindow M μ U k ∧ ∀ x : Real M, M.mem x.v E → IU821FO.OpenAt U 0 x := by
  obtain ⟨O,o,v,h⟩ := small_open ad p e
  obtain ⟨U,t⟩ := IU821FO.solo_open (P:=fun x => M.mem x.v O)
    (fun w => w.v.mem (V.const _)) o.2
  exact ⟨U,⟨O,o,h,fun x => (t x).symm⟩,fun x r => (t x).mpr (v _ r)⟩

def foldedPacket (x z : Real M) :=
  cp (tagOf d z) (readoutCode (observes d x) (observes d z))

def schedules (T₀ : N M → Real M → Real M) (h : N M) (x : Real M) :=
  tab h (fun j => foldedPacket d x (T₀ j x))

theorem packetFn (w : childList M T₀) (r : RV A y) :
    FnV A (fun t j => foldedPacket d (y t) (T₀ j (y t))) := by
  have f := w (Num.norm (V.last A)) r.up
  exact (tagOfV d f).cp (readoutCodeV (observationV _ _ r.up) (observationV _ _ f))

theorem schedules_coded (w : childList M T₀) (h : N M) :
    codedTicket M (schedules d T₀ h) :=
  fun {_Γ} {_A} {y} v => Num.tab (r:=fun t j => foldedPacket d (y t) (T₀ j (y t))) (Num.const _) (packetFn d w v)
end IU881.Freeze.Block.Fourier
