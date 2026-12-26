import IU311InternalOrdinalOwner

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

variable {d a b f : M.obj}

/-- Reverse KU for an arbitrary internally numbered split. It never
claims the entire fixed coordinate set is finite: the final category
hit takes place on the unmarked other factor. -/
theorem full_split_fromSlices (ad : AD M) (h : Split M d a b)
    (fi : Injects M d f) (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega) :
    FromSlices M d a := by
  intro P hp localP
  obtain ⟨U,openU,eqU⟩ := marked_bp_of_AD ad (empty_mark M d) fi toN
    (fun x => ¬ P x) hp.neg
  by_cases hit : ∃ z, Fits M d M.empty z ∧ M.mem z U
  · obtain ⟨z,hz,uz⟩ := hit
    obtain ⟨s,hs,sd,n,subU⟩ := openU z hz uz
    obtain ⟨t,ht,ta,exta⟩ := cyl_piece hs a
    let zA := fixSlots M a z
    let zB := fixSlots M b z
    have hA : Fits M a M.empty zA := ⟨restrict_array h.left hz.1,empty_sub _⟩
    have hB : ArrayOn M b zB := restrict_array h.right hz.1
    let catA := marked_category_of_AD ad (empty_mark M a)
      (fun i j hi hj h' => fi i j (h.left i hi) (h.left j hj) h')
      (fun i hi => toN i (h.left i hi))
    let catB := marked_category_of_AD ad (empty_mark M b)
      (fun i j hi hj h' => fi i j (h.right i hi) (h.right j hj) h')
      (fun i hi => toN i (h.right i hi))
    have bA := split_residual_sections ad h fi toN eqU
    obtain ⟨x,hx,cy,eqX,_⟩ := meet_two catA (cylSet_patch ht ta hA) bA
      (plain (P:=fun _ => True) (fun _ _ => True.intro))
    let y := glue M d a x zB
    have hy : Fits M d x y := glue_keeps h hx.1 hB
    have yU : M.mem y U := by
      apply subU y ⟨hy.1,empty_sub _⟩
      intro i hi k hk
      rcases (h.1 _).mp (sd _ hi) with ia | ib
      · have e := (mem_cylSet hx.1).mp cy i (exta _ hi ia) k hk
        change (M.mem k.v (read M zA i) ↔ _) at e
        rw [show zA = fixSlots M a z from rfl,read_fixed _ _ _ ia] at e
        change _ ↔ M.mem k.v (read M (glue M d a x zB) i)
        rwa [read_glue_left h x zB i ia]
      · change _ ↔ M.mem k.v (read M (glue M d a x zB) i)
        rw [read_glue_right h x zB i ib,show zB = fixSlots M b z from rfl,read_fixed _ _ _ ib]
    have lP := localP y hy.1
    change Residual M d (fixSlots M a (glue M d a x zB)) P at lP
    rw [fixed_glue_left h hx.1] at lP
    have tP := residual_tail_pull h hx.1 lP
    have tQ := residual_tail_pull h hx.1 eqX
    have match' : Patch M b M.empty (tailSet M d a b x U) := ⟨tail_open h hx.1 openU,
      zB,⟨hB,empty_sub _⟩,(tail_iff hB d a x U).mpr yU⟩
    obtain ⟨w,hw,mem,cond,yes⟩ := meet_two catB match' tQ tP
    exact (cond.mpr ((tail_iff hw.1 d a x U).mp mem) yes).elim
  · exact eqU.mono fun w hw eq => Classical.byContradiction fun h => hit ⟨w,hw,eq.mp h⟩

theorem full_FromSlices (ad : AD M) (suba : M.sub a d)
    (fi : Injects M d f) (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega) :
    FromSlices M d a :=
  full_split_fromSlices ad (complement_splits suba) fi toN

/-- Omega intersection after fixing a whole subarray, not merely a
finite mark. This exact fibre can be far smaller than a full board. -/
theorem split_omegaMeet (ad : AD M) (sp : Split M d a b) {x : M.obj} (hx : ArrayOn M a x)
    (fi : Injects M d f) (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega) :
    OmegaMeet M d x := by
  intro Q hQ r
  have rb (i : N M) := residual_tail_pull sp hx (r i)
  let R (i y : M.obj) := Q i (glue M d a x y)
  have compile : D (base M).up (fun t => R t.1 t.2) := by
    unfold R
    let g := vGlue (V.const d) (V.const a) (V.const x) (V.last (base M))
    have eqn := (V.last (base M).up).eq g.up
    have r' : D (base M).up.up (fun t => Q t.1.1 t.2) := by
      apply D.pull (B:=(base M).up.up) (r:=fun t => (t.1.1,t.2)) hQ
      intro k hk
      rcases hk with rfl|⟨v,hv,rfl⟩
      · exact .inl rfl
      · exact .inr ⟨_,.inr ⟨v,hv,rfl⟩,rfl⟩
    exact (D.ex (r:=fun t v => v = glue M d a x t.2 ∧ Q t.1 v) (eqn.and r')).congr fun _ => ⟨fun ⟨_,e,h⟩ => e ▸ h,fun h => ⟨_,rfl,h⟩⟩
  have sectionHit := marked_omegaMeet_of_AD ad (empty_mark M b)
    (fun i j hi hj e => fi i j (sp.right _ hi) (sp.right _ hj) e)
    (fun i hi => toN i (sp.right _ hi)) R compile rb
  exact residual_tail_lift sp hx sectionHit

theorem full_fixed_omegaMeet (ad : AD M) (adom : M.sub a d) {x : M.obj} (hx : ArrayOn M d x)
    (fi : Injects M d f) (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega) :
    OmegaMeet M d (fixSlots M a x) :=
  split_omegaMeet ad (complement_splits adom) (restrict_array adom hx) fi toN

end IU311Internal

#print axioms IU311Internal.full_FromSlices
#print axioms IU311Internal.full_fixed_omegaMeet
