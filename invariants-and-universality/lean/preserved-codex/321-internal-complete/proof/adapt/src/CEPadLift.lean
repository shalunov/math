import CESigma
open IU16410 IU823FO Classical
noncomputable section
namespace CE321.Bridge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

variable {U e lft : M.obj}
theorem ranked (r a : M.obj)
    (step : ∀ i : N M, (∀ j : N M, M.mem (read M r j.v) (read M r i.v) →
      Test M U (fun x => M.mem x (read M a j.v))) →
      Test M U (fun x => M.mem x (read M a i.v))) :
    ∀ i : N M, Test M U (fun x => M.mem x (read M a i.v)) := by
  intro i; apply byContradiction; intro bad
  let B := cut M M.omega fun j => ¬ Test M U (fun x => M.mem x (read M a j))
  have d : D (base M) (fun j => ¬ Test M U (fun x => M.mem x (read M a j))) := by
    unfold Test Tape; pf
  have v : V (base M) (read M r) := by pf
  let C := img M B (read M r)
  have incl (j : N M) (h : ¬ Test M U (fun x => M.mem x (read M a j.v))) :
      M.mem (read M r j.v) C := (mem_img _ v _).mpr ⟨_,(mem_cut _ d _).mpr ⟨j.ok,h⟩,rfl⟩
  obtain ⟨z,hz,g⟩ := M.foundation C (fun e => M.empty_spec _ (e ▸ incl i bad))
  obtain ⟨j,t,rfl⟩ := (mem_img _ v _).mp hz
  obtain ⟨k,n⟩ := (mem_cut _ d _).mp t
  exact n (step ⟨j,k⟩ fun w hw => byContradiction fun b => g _ hw (incl w b))

theorem rootTest (s : Sigma M U) (h : IU311Internal.BorelLift M e lft) (i j : N M) :
    Test M U (fun x => IU311Internal.Digit M (read M lft x) i j) := by
  obtain ⟨_,_,r,a,_,_,_,_,_,_,_,_,nodes,rt⟩ := h
  obtain ⟨k,_,R⟩ := rt i j
  suffices H : ∀ k : N M, Test M U (fun x => M.mem x (read M a k.v)) from
    (H k).congr fun x hx => (R _ ((pad _).mpr hx)).symm
  apply ranked r
  intro u ih
  rcases (nodes u).2.2 with ⟨_,o⟩|⟨m,_,_,lt,E⟩|⟨C,_,_,sub,lt,E⟩
  · exact openTest s o
  · exact ((ih m lt).neg s).congr fun _ hx => (E _ ((pad _).mpr hx)).symm
  have F : Test M U (fun x => ∃ t : N M, M.mem t.v C ∧ M.mem x (read M a t.v)) := by
    apply exTest s
    · pf
    intro t; exact guardTest s _ (fun ht => ih t (lt _ ht))
  apply F.congr
  intro x hx; rw [E _ ((pad _).mpr hx)]
  exact ⟨fun ⟨t,p,q⟩ => ⟨_,p,q⟩,fun ⟨t,p,q⟩ => ⟨⟨t,sub _ p⟩,p,q⟩⟩

theorem borel (h : IU311Internal.BorelLift M e lft) : BorelLift M e lft := by
  refine ⟨fun _ _ => transfer_names h,?_⟩
  intro U s i j
  cases j with
  | none =>
    apply ((rootTest s h i 0).neg s).congr
    intro x _
    change (¬ IU311Internal.Digit M (read M lft x) i 0) ↔ read M (read M lft x) i.v = IU311Internal.blank M
    simp [IU311Internal.Digit]
  | some k =>
    apply (rootTest s h i (S k)).congr
    intro x hx
    have v := (pad _).mp (h.2.1 x ((pad x).mpr hx)).1
    rcases v.2 i with a|a
    · rw [IU311Internal.digit_bit _ _ _ ((M.power_spec _ _).mpr a)]
      exact (and_iff_right a).symm
    exact iff_of_false (fun e => e.1 a)
      (fun e => real_blank M (show M.sub (blank M) M.omega from a ▸ e.1))

end CE321.Bridge
