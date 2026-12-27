import IU881FlipSeparation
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

def sideAgreement (n b : N M) :=
  ClopenDiff M (IU882.C M) (tapeSet M (fun x => ∃ i, splitBank d n b i x))

theorem side_full (ad : AD M) (n : N M) (t : b = 0 ∨ b = 1) :
    fullEvent M d.μ (sideAgreement d n b) :=
  full_not_zero d.m (null_ex d.m (split_code d n b) (fun _ => split_null d ad n _ _ _ _ t _ _))

theorem side_inclusion (ad : AD M) (t : b = 0 ∨ b = 1) (v : n < k) (x : Real M)
    (u : M.mem x.v (flipCore d n)) (s : M.mem x.v (sideAgreement d n b)) :
    M.sub (selectedBit d n k b (orbitFlip n x)) (selectedBit d n k b x) := by
  intro z h
  have a := selected_cut d ad n k t (orbitFlip n x)
  let q := qRead M z
  have e : qCode q = z := qCode_read (((numerical_cut_spec _).mp a.1).1 _ h)
  have p : cutHas (selectedBit d n k b (orbitFlip n x)) q := by rwa [cutHas,e]
  obtain ⟨r,g,w⟩ := numerical_cut_round a.1 p
  apply Classical.byContradiction
  intro f
  apply ((clopenDiff_spec _ _ _).mp s).2
  apply (tapeSet_real (tape_ex (split_code d n b)) x).mpr
  refine ⟨cp k (cp (Cyl x k) (cp (flipIndex d n x) (cp (flipIndex d n (orbitFlip n x))
    (cp (cp q.num q.den) (cp r.num r.den))))),?_⟩
  simp only [splitBank,lo_cp,hi_cp]
  change splitWitness d n b k (Cyl x k) _ _ (qRead M (qCode q)) (qRead M (qCode r)) x
  rw [qRead_code,qRead_code]
  exact ⟨v,w,a.2 _ g,u,rfl,rfl,rfl,by rwa [cutHas,e],g⟩

def forwardSet (n : N M) :=
  TapeMeet M (posteriorCore d n) (TapeMeet M (sideAgreement d n 0) (sideAgreement d n 1))

def bilateralSet (n : N M) := TapeMeet M (forwardSet d n) (flipPull n (forwardSet d n))

theorem forward_full (ad : AD M) (n : N M) : fullEvent M d.μ (forwardSet d n) :=
  full_meet_event d.m (posterior_core_full d ad n) (full_meet_event d.m
    (side_full d ad n (.inl rfl)) (side_full d ad n (.inr rfl)))

theorem bilateral_full (ad : AD M) (n : N M) : fullEvent M d.μ (bilateralSet d n) := by
  have t := forward_full d ad n
  exact full_meet_event d.m t ⟨flip_borel n t.1,(flip_mass d.m n t.1).trans t.2⟩

theorem bilateral_mem (n : N M) (x : Real M) :
    M.mem x.v (bilateralSet d n) ↔ M.mem x.v (forwardSet d n) ∧
      M.mem (orbitFlip n x).v (forwardSet d n) := by
  rw [bilateralSet,tapeMeet_spec,flip_mem]

theorem forward_inclusion (ad : AD M) (t : b = 0 ∨ b = 1) (v : n < k) (x : Real M)
    (s : M.mem x.v (forwardSet d n)) :
    M.sub (selectedBit d n k b (orbitFlip n x)) (selectedBit d n k b x) := by
  rw [forwardSet,tapeMeet_spec,tapeMeet_spec] at s
  apply side_inclusion d ad t v x (posterior_core_mem d ad n x s.1).1
  rcases t with rfl|rfl
  · exact s.2.1
  exact s.2.2

/-- Both least indices are computed from their own ordered pair of names.
Agreement uses equality on tested events, without identifying the indices. -/
theorem bilateral_refinement (ad : AD M) (t : b = 0 ∨ b = 1) (v : n < k) (x : Real M)
    (s : M.mem x.v (bilateralSet d n)) :
    selectedBit d n k b x = selectedBit d n k b (orbitFlip n x) := by
  obtain ⟨a,c⟩ := (bilateral_mem d n x).mp s
  have g := forward_inclusion d ad t v _ c
  rw [orbitFlip_invol] at g
  exact eqSub g (forward_inclusion d ad t v _ a)

end IU881.Freeze
