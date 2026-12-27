import IU881ChildCore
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

def childSlot (T n j t : N M) (r : Real M) := look (look T (cp t (Cyl r n))) j

def exactChild (T n j : N M) (x z : Real M) :=
  let c := childSlot T n j (tagOf d x) (observes d x)
  soundInput d z ∧ lo c = tagOf d z ∧
    Machine.Smallest (childRun (observes d x) (observes d z)) (hi c) ∧
    ∀ i, IU863.Result (bit (observes d x)) (hi c) i (bit (observes d z) i)

def correctAt (T₀ : N M → Real M → Real M) (h T n : N M) (x : Real M) :=
  soundInput d x ∧ ∀ j, j < h → exactChild d T n j x (T₀ j x)

theorem childSlot_computable (T n j t : N M) (r : Real M) :
    Computes (bit r) (fun _ => childSlot T n j t r) :=
  (slot_computable n T t r).look (Computes.kon j)

theorem read_child (w : childList M T₀) (s : ∀ j, coordinatePair M (T₀ j))
    (h T n : N M) (t : soundInput d x) (v : ∀ j, soundInput d (T₀ j x))
    (u : look T (lookupSlot d n x) = schedules d T₀ h x) :
    correctAt d T₀ h T n x := by
  have y := (packetFn d (T₀:=T₀) w (A:=base M) (RV.const x)).internal M.empty
  refine ⟨t,fun j b => ?_⟩
  have e := sound_transition d t (v j) (coordinate_degree (s j) x)
  have c := readout_correct ((degree_eq _ _).mp e).2
  have a : childSlot T n j (tagOf d x) (observes d x) = foldedPacket d x (T₀ j x) :=
    (congrArg (fun z => look z j) u).trans (look_tab y b)
  unfold exactChild
  dsimp only
  rw [a,foldedPacket,lo_cp,hi_cp]
  exact ⟨v j,rfl,c,childRun_output c.1⟩

theorem finite_child_table (ad : AD M) (t : revealedSystem d) (w : childList M T₀)
    (s : ∀ j, coordinatePair M (T₀ j)) (h k : N M) :
    ∃ U T n, smallWindow M d.μ U k ∧
      ∀ x, ¬ IU821FO.OpenAt U 0 x → correctAt d T₀ h T n x := by
  obtain ⟨E,e,r⟩ := children_ready d t w s
  obtain ⟨B,b,g⟩ := discard_null d e (S (S k))
  obtain ⟨C,c,n,T,v⟩ := finite_table d (ρ:=schedules d T₀ h) ad t
    (schedules_coded d (T₀:=T₀) w h) (S (S k))
  obtain ⟨U,u,f⟩ := window_cover ad d.m (tiny_pair d.m b c)
  refine ⟨U,T,n,u,fun x a => ?_⟩
  have p := mt (f x) a
  rw [tapeUnion_spec,not_or] at p
  exact read_child d w s h T n (v x p.2).1 (r x (g x p.1)) (v x p.2).2
end IU881.Freeze.Block.Fourier
