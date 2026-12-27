import IU881PrefixComparison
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

/-- Coordinate j of width w after p prefix bits has offset a = p+j. -/
def lineSlot (a w i : N M) := plus a (IU862.Native.Arithmetic.times w i)

theorem lineSlotV (a w : N M) (h : Num A i) : Num A (fun t => lineSlot a w (i t)) :=
  (Num.const a).add (numTimes (Num.const w) h)

theorem line_strict (a : N M) (s : 0 < w) (h : n < k) :
    lineSlot a w n < lineSlot a w k := by
  have g := monoR a (Sle.mpr ((mul_lt_cancel_left s).mpr h))
  rw [ps] at g
  exact Sle.mp g

theorem line_le (a : N M) (s : 0 < w) (h : n ≤ k) :
    lineSlot a w n ≤ lineSlot a w k := by
  rcases h with rfl|h
  · exact .inl rfl
  exact .inr (line_strict a s h)

theorem line_unique (a : N M) (s : 0 < w) (h : lineSlot a w n = lineSlot a w k) : n = k := by
  rcases total n k with (g|g)|g
  · exact g
  · exact (ne_of_lt (line_strict a s g) h).elim
  exact (ne_of_lt (line_strict a s g) h.symm).elim

def carries (a w b k : N M) (x : Real M) := ∀ i, i < k → bit x (lineSlot a w i) = b

theorem carries_code (a w b : N M) : tapeSequence M (carries a w b) := by
  intro Γ A i y h v
  apply D.allN
  have j := Num.norm (V.last A)
  exact (j.lt h.up).imp ((v.up.bit.call (lineSlotV a w j)).eq (Num.const _))

theorem carries_step (a w b k : N M) (x : Real M) :
    carries a w b (S k) x ↔ carries a w b k x ∧ bit x (lineSlot a w k) = b := by
  refine ⟨fun h => ⟨fun i t => h i (trans t (next _)),h _ (next _)⟩,fun h i u => ?_⟩
  rcases ltS.mp u with rfl|t
  · exact h.2
  exact h.1 i t

theorem slot_test (i b : N M) : BTest M (fun z => bit z i = b) := by
  have d : Region M (fun z => bit z i = b) := fun v => (v.bit.call (Num.const _)).eq (Num.const _)
  refine ⟨d,actualBorel_open ⟨fun _ a => ((tapeSet_mem d _).mp a).1,fun x h => ?_⟩⟩
  exact ⟨S i,fun y g => (tapeSet_real d y).mpr ((g i (next _)).symm.trans ((tapeSet_real d x).mp h))⟩

theorem carries_test (a w b k : N M) : BTest M (carries a w b k) :=
  test_all (J:=fun i x => i < k → bit x (lineSlot a w i) = b)
    (fun u v => (u.lt (Num.const k)).imp ((v.bit.call (lineSlotV a w u)).eq (Num.const b)))
    (fun _ => (test_const M _).implies (slot_test _ _))

def carryCell (a w b k : N M) := tapeSet M (carries a w b k)

theorem carry_mem (a w b k : N M) (x : Real M) :
    M.mem x.v (carryCell a w b k) ↔ carries a w b k x :=
  tapeSet_real (carries_test a w b k).code _

theorem carries_flip (a b k : N M) (s : 0 < w) (x : Real M) :
    carries a w b k (orbitFlip (lineSlot a w k) x) ↔ carries a w b k x := by
  apply forall_congr'
  intro i
  by_cases u : i < k
  · rw [orbitFlip_bit,ite_eq_right (ne_of_lt (line_strict a s u))]
  simp [u]

theorem carry_children (a k : N M) (s : 0 < w) (t : b = 0 ∨ b = 1) (x : Real M) :
    carries a w b (S k) (orbitFlip (lineSlot a w k) x) ↔
      carries a w b k x ∧ ¬ bit x (lineSlot a w k) = b := by
  rw [carries_step,carries_flip a b k s,orbitFlip_bit,ite_eq_left rfl]
  rcases t with rfl|rfl <;> rcases two_bits x (lineSlot a w k) with g|g <;>
    simp [g,nz,Ne.symm nz]

theorem carry_split (m : NativeFair M μ) (a k : N M) (s : 0 < w) (t : b = 0 ∨ b = 1) :
    read M μ (carryCell a w b k) = twiceCut M (read M μ (carryCell a w b (S k))) := by
  let i := lineSlot a w k
  have y : M.mem (carryCell a w b (S k)) (ActualBorel M) := (carries_test a w b (S k)).borel
  have f : cellFork M (carryCell a w b k) (carryCell a w b (S k)) (flipPull i (carryCell a w b (S k))) := by
    apply fork_intro
    · intro z
      by_cases v : M.mem z (IU882.C M)
      · obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp v
        rw [flip_mem,carry_mem,carry_mem,carry_mem,carry_children a k s t,carries_step]
        tauto
      exact iff_of_false (fun h => v (((actualBorel_spec _).mp (carries_test a w b k).borel).1 _ h))
        (fun h => h.elim (fun l => v (((actualBorel_spec _).mp y).1 _ l))
          (fun l => v (((actualBorel_spec _).mp (flip_borel i y)).1 _ l)))
    intro z h
    obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp y).1 _ h.1)
    rw [flip_mem,carry_mem,carry_mem,carry_children a k s t,carries_step] at h
    exact h.2.2 h.1.2
  rw [fork_mass m.1 f y (flip_borel i y),flip_mass m i y]
  rfl

end IU881.Freeze
