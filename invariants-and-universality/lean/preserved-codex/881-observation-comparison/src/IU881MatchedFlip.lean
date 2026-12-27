import IU881ProgramBorel
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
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

theorem core_flipped (n : N M) (x : Real M) :
    M.mem (orbitFlip n x).v (flipCore d n) ↔ M.mem x.v (flipCore d n) := by
  rw [flip_core_mem,flip_core_mem,orbitFlip_invol,and_comm]

theorem reverse_on_core (n l : N M) (x : Real M) (u : M.mem x.v (flipCore d n)) :
    reverseIndex (flipIndex d n x) l (observes d x) ↔ flipIndex d n (orbitFlip n x) = l := by
  have v := (core_flipped d n x).mpr u
  rw [reverseIndex,read_program_core d n x u,flip_index_iff]
  simp only [v,not_true_eq_false,false_and,or_false,true_and,leastIndex,otherName,orbitFlip_invol]

variable {S₁ S₂ : Real M → Prop}

def pairTest (j l : N M) (S₁ S₂ : Real M → Prop) (y : Real M) :=
  S₁ y ∧ S₂ (readProgram j y) ∧ reverseIndex j l y

theorem paired_name_test (j l : N M) (p : BTest M S₁) (q : BTest M S₂) :
    BTest M (pairTest j l S₁ S₂) :=
  p.conj ((q.program j).conj (reverse_test j l))

def pairSlice (n a j l : N M) (S₁ S₂ : Real M → Prop) :=
  markedTest d (marked M a (indexClass d n j)) (tapeSet M (pairTest j l S₁ S₂))

theorem slice_borel (n a j l : N M) (p : BTest M S₁) (q : BTest M S₂) :
    M.mem (pairSlice d n a j l S₁ S₂) (ActualBorel M) :=
  markedTest_borel d (marked_borel a (index_borel d n j)) (paired_name_test j l p q).borel

theorem paired_slice_mem (n a j l : N M) (p : BTest M S₁) (q : BTest M S₂) (x : Real M) :
    M.mem x.v (pairSlice d n a j l S₁ S₂) ↔
      (InCyl x a ∧ flipIndex d n x = j) ∧ pairTest j l S₁ S₂ (observes d x) := by
  rw [pairSlice,markedTest,marked,tapeMeet_spec,tapeMeet_spec,inputCell_spec,index_mem,pull_mem,
    view_eq,and_iff_right (show M.mem x.v (IU882.C M) from (M.power_spec _ _).mpr x.sub),
    and_iff_right (show M.mem x.v (IU882.C M) from (M.power_spec _ _).mpr x.sub),
    tapeSet_real (paired_name_test j l p q).code]
  rfl

theorem core_slice (n a j l : N M) (p : BTest M S₁) (q : BTest M S₂)
    (x : Real M) (u : M.mem x.v (flipCore d n)) :
    M.mem x.v (pairSlice d n a j l S₁ S₂) ↔ InCyl x a ∧ flipIndex d n x = j ∧
      flipIndex d n (orbitFlip n x) = l ∧ S₁ (observes d x) ∧ S₂ (observes d (orbitFlip n x)) := by
  rw [paired_slice_mem d n a j l p q x,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  rintro rfl
  rw [pairTest,reverse_on_core d n l x u,read_program_core d n x u,otherName]
  tauto

theorem slice_flip_mass (n a w j l : N M) (p : BTest M S₁) (q : BTest M S₂)
    (v : ∀ x, InCyl x a ↔ InCyl (orbitFlip n x) w) :
    read M d.μ (pairSlice d n a j l S₁ S₂) = read M d.μ (pairSlice d n w l j S₂ S₁) := by
  have g := slice_borel d n a j l p q
  have h := slice_borel d n w l j q p
  have t := flip_core_borel d n
  have r := flip_core_full d n
  rw [← flip_mass d.m n h,conull_meet d.m g t r,conull_meet d.m (flip_borel n h) t r]
  apply congrArg (read M d.μ)
  apply M.ext
  intro z
  rw [tapeMeet_spec,tapeMeet_spec]
  by_cases u : M.mem z (flipCore d n)
  · obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp t).1 _ u)
    rw [flip_mem,core_slice d n a j l p q _ u,core_slice d n w l j q p _ ((core_flipped d n x).mpr u),
      orbitFlip_invol,v]
    tauto
  simp [u]

theorem flip_word_iff (n k : N M) (x z : Real M) :
    InCyl z (Cyl x k) ↔ InCyl (orbitFlip n z) (Cyl (orbitFlip n x) k) := by
  constructor
  · intro t
    apply (own _ _).transfer
    rw [Cyl,lo_tab]
    exact orbitFlip_prefix n (agreeCyl t)
  intro t
  have e := orbitFlip_prefix n (show TapePrefix M k (orbitFlip n x) (orbitFlip n z) from agreeCyl t)
  rw [orbitFlip_invol,orbitFlip_invol] at e
  exact (own _ _).transfer (by rw [Cyl,lo_tab]; exact e)

theorem flip_child_iff (x z : Real M) (v : n < k) (t : b = 0 ∨ b = 1) :
    InCyl z (extend (Cyl x k) b) ↔ InCyl (orbitFlip n z) (extend (Cyl (orbitFlip n x) k) b) := by
  rw [next_word (n:=k) ⟨x,rfl⟩ _ t,next_word (n:=k) ⟨orbitFlip n x,rfl⟩ _ t,flip_word_iff n,
    orbitFlip_bit,ite_eq_right (Ne.symm (ne_of_lt v))]

end IU881.Freeze
