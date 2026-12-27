import IU862Strict

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4300000
set_option maxRecDepth 6200

/-- The canonical image law is defined on every internal subset. -/
def ImageLaw (M : Model.{u}) (L g : M.obj) :=
  collect M fun E => M.sub E (Deg M) ∧ Big M L (fun x => M.mem (read M g x) E)

theorem imageLaw_spec (L g E : M.obj) :
    M.mem E (ImageLaw M L g) ↔
      M.sub E (Deg M) ∧ Big M L (fun x => M.mem (read M g x) E) := by
  apply collect_spec
  obtain ⟨S,e⟩ := sep (M.power (Deg M))
    (dBig L (p:=fun A x => M.mem (read M g x) A) (((V.const g).rd (V.last (base M))).mem (V.root M).up))
  exact ⟨S,fun A => (e A).trans (and_congr (M.power_spec _ _) Iff.rfl)⟩

theorem vImageLaw {Γ : Type u} {A : Ctx M Γ} (L : M.obj) {g : Γ → M.obj} (dg : V A g) :
    V A (fun t => ImageLaw M L (g t)) := by
  apply V.spec (r:=fun t U => ∀ E, M.mem E U ↔
    M.sub E (Deg M) ∧ Big M L (fun x => M.mem (read M (g t) x) E))
  · apply D.all
    exact ((V.last A.up).mem (V.last A).up).iff
      ((dSub (V.last _) (V.const _)).and
        (dBig L ((dg.up.up.up.rd (V.last _)).mem (V.last A.up).up)))
  · exact fun t U => ⟨fun h => M.ext _ _ fun E => (h E).trans (imageLaw_spec L _ E).symm,
      by rintro rfl; exact imageLaw_spec _ _⟩

theorem imageLaw_unique {L g U : M.obj} (l : Ultra M (Deg M) L)
    (m : Maps M (Deg M) (Deg M) g) (u : Ultra M (Deg M) U)
    (p : Pushes M (Deg M) L (Deg M) U g) : U = ImageLaw M L g := by
  apply M.ext
  intro E
  rw [imageLaw_spec,← push_inv_big l m]
  exact ⟨fun h => ⟨u.sub h,(p E (u.sub h)).mp h⟩,fun h => (p E h.1).mpr h.2⟩

/-- Internal replacement collects all the image laws of the witness bank.
Neither a supplied sequence of target laws nor a choice principle is used. -/
theorem image_roster {F L : M.obj} (l : Ultra M (Deg M) L) (f : WitnessBank M F) :
    ∃ W, Maps M M.omega (M.power (M.power (Deg M))) W ∧
      (∀ n : N M, Ultra M (Deg M) (read M W n.v)) ∧
      (∀ n : N M, Pushes M (Deg M) L (Deg M) (read M W n.v) (read M F n.v)) ∧
      ∀ n : N M, ∀ U, Ultra M (Deg M) U →
        Pushes M (Deg M) L (Deg M) U (read M F n.v) → U = read M W n.v := by
  let Y := fun i => ImageLaw M L (read M F i)
  have map (i : N M) : Maps M (Deg M) (Deg M) (read M F i.v) :=
    (mapSpace_spec _ _ _).mp (f.2 _ i.ok)
  have good (i : N M) : Ultra M (Deg M) (Y i.v) ∧
      Pushes M (Deg M) L (Deg M) (Y i.v) (read M F i.v) := by
    obtain ⟨U,u,p⟩ := push_along l (map i)
    have e : U = Y i.v := imageLaw_unique l (map i) u p
    rw [← e]
    exact ⟨u,p⟩
  obtain ⟨W,w,e⟩ := realize M.omega (M.power (M.power (Deg M))) Y
    (vImageLaw L ((V.const F).rd (V.root M))) (by
      intro i hi
      exact (M.power_spec _ _).mpr (fun _ h =>
        (M.power_spec _ _).mpr ((good ⟨i,hi⟩).1.sub h)))
  refine ⟨W,w,fun n => ?_,fun n => ?_,fun n U u p => ?_⟩
  · rw [e _ n.ok]
    exact (good n).1
  · rw [e _ n.ok]
    exact (good n).2
  · rw [e _ n.ok]
    exact imageLaw_unique l (map n) u p

end IU862.Native.Bridge
end
