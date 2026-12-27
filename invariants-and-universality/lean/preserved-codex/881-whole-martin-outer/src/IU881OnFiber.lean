import IU881SectionChoice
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

def atLaw (z : Real M) := IU823FO.read M (kernelGraph d) z.v

theorem at_probability (ad : AD M) (z : Real M) : BorelProbability M (atLaw d z) :=
  section_probability d (kernel_at_data d ad) z

theorem pick_section (ad : AD M) (p : fullEvent M d.μ E) :
    ∃ z : Real M, IU823FO.read M (atLaw d z) (ClopenDiff M (IU882.C M) E) = M.empty ∧
      ∀ i, M.mem z.v (inputCell M i) → IU823FO.read M (atLaw d z) (away d (inputCell M i)) = M.empty := by
  have q := (actualBorel_sigma M).2.2.1 _ p.1
  have a := section_zero d ad (actualBorel_sigma M).2.1 q
    (no_mass d.m.1 q (borel_meet q (pull_borel d.e (actualBorel_sigma M).2.1))
      (fun _ u => ((tapeMeet_spec _ _ _).mp u).1) (full_complement d.m.1 p.1 p.2))
  have b := wrong_zero d ad
  obtain ⟨z,v⟩ := pick_outside (observed_law d) (borel_union_two a.1 b.1)
    (probability_null_pair (observed_law d) a.1 b.1 a.2 b.2)
  rw [tapeUnion_spec,tapeSet_real (P:=leaks d _ _) (fun y => leaksV d (V.const _) (V.const _) y),
    tapeSet_real (tape_ex (F:=wrongName d) (wrong_code d))] at v
  exact ⟨z,byContradiction (fun w => v (.inl ⟨(M.power_spec _ _).mpr z.sub,w⟩)),
    fun i h => byContradiction (fun w => v (.inr ⟨i,h,w⟩))⟩

def disagreement (z : Real M) (n : N M) (x : Real M) :=
  M.mem x.v (away d (inputCell M (Cyl z n)))

theorem disagreementV (z : Real M) : tapeSequence M (disagreement d z) :=
  fun i x => x.v.mem (vClopenDiff (V.const _) (obsPullV _ _ (inputCellV (cylD (RV.const _) i))))

theorem agrees_all (x z : Real M) (t : ¬ ∃ n, disagreement d z n x) : observes d x = z := by
  have r : M.mem x.v (IU882.C M) := (M.power_spec _ _).mpr x.sub
  apply Real.by_bit
  intro i
  have g : M.mem x.v (obsPull M d.G d.B (inputCell M (Cyl z (S i)))) :=
    byContradiction (fun u => t ⟨S i,(clopenDiff_spec _ _ _).mpr ⟨r,u⟩⟩)
  rw [pull_mem,view_eq,inputCell_spec,view_eq] at g
  exact (agreeCyl g.2.2 i (next i)).symm

theorem section_core (ad : AD M) {P₁ : Real M → Prop} (t : conullAt d P₁) :
    ∃ z : Real M, ∃ U, fullEvent M (atLaw d z) U ∧
      ∀ x : Real M, M.mem x.v U → P₁ x ∧ observes d x = z ∧ M.mem x.v (liveTape d) := by
  have h : fullEvent M d.μ (liveTape d) := ⟨live_borel _ _ _,live_tape_full d⟩
  obtain ⟨E,e,p⟩ := t
  have f := full_meet_event d.m e h
  obtain ⟨z,q,r⟩ := pick_section d ad f
  have b := at_probability d ad z
  have w : tapeSequence M (disagreement d z) := disagreementV d z
  have j : zeroEvent M (atLaw d z) (fun x => ∃ n, disagreement d z n x) := by
    apply zero_family b w
    intro i
    let A := away d (inputCell M (Cyl z i))
    have a : M.mem A (ActualBorel M) :=
      (actualBorel_sigma M).2.2.1 _ (pull_borel d.e (prefix_borel _))
    have y : tapeSet M (disagreement d z i) = A := by
      apply M.ext
      intro x
      rw [tapeSet_mem (P:=disagreement d z i) (fun u => w (Num.const i) u)]
      constructor
      · rintro ⟨v,u⟩
        obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp v
        rwa [view_eq] at u
      intro u
      have v := ((actualBorel_spec _).mp a).1 _ u
      obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp v
      rw [view_eq]
      exact ⟨v,u⟩
    unfold zeroEvent
    rw [y]
    exact ⟨a,r _ ((inputCell_spec _ _).mpr ⟨(M.power_spec _ _).mpr z.sub,by rw [view_eq]; exact own _ _⟩)⟩
  have u := (actualBorel_sigma M).2.2.1 _ f.1
  have a := borel_union_two u j.1
  have s := zero_complement b a (probability_null_pair b u j.1 q j.2)
  refine ⟨z,_,⟨(actualBorel_sigma M).2.2.1 _ a,s⟩,fun x v => ?_⟩
  rw [complement_real,tapeUnion_spec,complement_real,not_or,not_not,tapeMeet_spec,
    tapeSet_real (tape_ex (F:=disagreement d z) w)] at v
  exact ⟨p _ v.1.1,agrees_all d x z v.2,v.1.2⟩
end IU881.Freeze.Block.Fourier
