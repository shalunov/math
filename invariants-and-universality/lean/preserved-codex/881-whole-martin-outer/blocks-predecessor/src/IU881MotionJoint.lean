import IU881MotionIndex
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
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

variable (T₁ : Motion l m)

def canRead (x : Real M) := ∃ j, leastProgram d T₁ j x

def joint := TapeMeet M (tapeSet M (canRead d T₁)) (T₁.pull (tapeSet M (canRead d T₁.inv)))

theorem readable : BTest M (canRead d T₁) := test_ex (leastD d T₁) (least_test d T₁)

theorem joint_borel : M.mem (joint d T₁) (ActualBorel M) :=
  borel_meet (readable d T₁).borel (T₁.law d.m (readable d T₁.inv).borel).1

theorem joint_mem (x : Real M) :
    M.mem x.v (joint d T₁) ↔ canRead d T₁ x ∧ canRead d T₁.inv (T₁.go x) := by
  rw [joint,tapeMeet_spec,T₁.mem,tapeSet_real (readable d T₁).code,tapeSet_real (readable d T₁.inv).code]

theorem joint_inv (x : Real M) :
    M.mem (T₁.go x).v (joint d T₁.inv) ↔ M.mem x.v (joint d T₁) := by
  rw [joint_mem,joint_mem,and_comm]
  change canRead d T₁ (T₁.back (T₁.go x)) ∧ _ ↔ _
  rw [T₁.undo]

theorem joint_full (h : eligible d T₁) : fullEvent M d.μ (joint d T₁) := by
  obtain ⟨U,e,t⟩ := h
  have g : fullEvent M d.μ (liveTape d) := ⟨live_borel _ _ _,live_tape_full d⟩
  have f := full_meet_event d.m e (full_meet_event d.m g (T₁.full d.m g))
  have b := joint_borel d T₁
  refine ⟨b,eqSub ((fair_law d.m).2.2.1 _ b) ?_⟩
  rw [← f.2]
  apply probability_mono d.m.1 f.1 b
  intro z u
  obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp f.1).1 _ u)
  have c : Region M (fun z => ∃ i, live M d.G d.B i z) :=
    tape_ex (F:=live M d.G d.B) (fun u v => liveD' _ _ u v)
  rw [tapeMeet_spec,tapeMeet_spec,T₁.mem,liveTape,tapeSet_real c,tapeSet_real c] at u
  obtain ⟨a,⟨i,v⟩,j,w⟩ := u
  have p : degree (observes d x) = degree (observes d (T₁.go x)) := by
    unfold observes
    rw [observation_degree d.e v,observation_degree d.e w]
    exact d.e.2.2.1 i j _ _ v w (t x a)
  obtain ⟨o,s⟩ := (degree_eq _ _).mp p
  rw [joint_mem]
  refine ⟨(least_tagged 0 _ _).mp s,?_⟩
  change ∃ j, Machine.Smallest (Tagged 0 (observes d (T₁.go x))
    (observes d (T₁.back (T₁.go x)))) j
  rw [T₁.undo]
  exact (least_tagged 0 _ _).mp o

theorem joint_program (x : Real M) (u : M.mem x.v (joint d T₁)) :
    leastProgram d T₁ (label d T₁ x) x := by
  obtain ⟨j,p⟩ := ((joint_mem d T₁ x).mp u).1
  rwa [least_label d T₁ p]

theorem joint_read (x : Real M) (u : M.mem x.v (joint d T₁)) :
    readProgram (label d T₁ x) (observes d x) = observes d (T₁.go x) := by
  apply Real.by_mem
  intro i
  rw [← IU821FO.bit_one,← IU821FO.bit_one,read_program_bit]
  exact recognizes_readback (joint_program d T₁ x u).1.2 (singleton_tag _) _

theorem joint_reverse (j : N M) (x : Real M) (u : M.mem x.v (joint d T₁)) :
    reverseIndex (label d T₁ x) j (observes d x) ↔ label d T₁.inv (T₁.go x) = j := by
  rw [reverseIndex,joint_read d T₁ x u]
  have h := joint_program d T₁.inv _ ((joint_inv d T₁ x).mpr u)
  change Machine.Smallest (Tagged 0 (observes d (T₁.go x)) (observes d (T₁.back (T₁.go x)))) _ at h
  rw [T₁.undo] at h
  exact ⟨fun v => Machine.Smallest.eq h v,fun g => g ▸ h⟩

end IU881.Freeze.Block
