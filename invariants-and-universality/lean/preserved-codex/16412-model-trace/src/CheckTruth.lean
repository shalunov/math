import ValuationTransport

/-! Truth for a name compared with a check object. Induction is by
foundation in the extension, using the internal valuation graph and the
ground comparison table as parameters in separation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
universe u
namespace IU16410.NameProof

theorem dFailure {M : ZFCModel.{u}} : FO M (fun s => ∃ σ,
    M.mem σ (s 1) ∧ M.mem σ (s 2) ∧ ¬ Agrees M (s 3) (s 4) (s 5) σ (s 0)) := by
  unfold Agrees
  repeat' first | apply dCell | apply dent | apply dmem | apply dnot | apply diff | apply dex | apply dand

theorem strengthen {M : ZFCModel.{u}} {D P T σ x p t : M.obj} (fixed : Fixed M D P T)
    (hs : M.mem σ D) (hx : M.mem x D) (hp : M.mem p P) (ht : M.mem t P)
    (hpt : M.sub p t) (hc : Cell M T σ x p) : Cell M T σ x t := by
  have step := (fixed _ _ _ hs hx hp).mp hc
  apply (fixed _ _ _ hs hx ht).mpr
  exact ⟨fun _ _ _ hj hi h => step.1 _ _ _ hj hi ⟨h.1,sub_trans (M := M) hpt h.2⟩,
    fun _ _ hi h => step.2 _ _ hi ⟨h.1,sub_trans (M := M) hpt h.2⟩⟩

variable {E : CohenExtension.{u}} {D P T σ x : E.ground.obj} {d v : E.extension.obj}
variable (hP : ∀ p, E.ground.mem p P ↔ E.ground.AddCondition p)
  (hd : E.ground.isTrans D) (fixed : Fixed E.ground D P T) (H : Eval E d v)
include hP hd fixed H

theorem comparison_step (hs : E.ground.mem σ D) (ha : Active E d σ)
    (hx : E.ground.mem x D)
    (ih : ∀ z, E.ground.mem z x → ∀ ρ, E.ground.mem ρ D → Active E d ρ →
      Comparison E T v ρ z) : Comparison E T v σ x := by
  constructor
  · intro he
    obtain ⟨q,hq,hcase⟩ := generic_decision (E := E) hP fixed hs hx
    rcases hcase with good | ⟨ρ,r,hr,hρ,hrq,bad⟩ | ⟨z,hz,bad⟩
    · exact ⟨_,hq,good⟩
    · have hg := E.weaker _ _ hq ((hP _).mp hr) hrq
      have hm := (H.members ha _).mpr ⟨ρ,r,hg,hρ,rfl⟩
      rw [he] at hm
      obtain ⟨z,hz,ez⟩ := (E.membership _ _).mp hm
      obtain ⟨p,hp,hc⟩ := (ih z hz ρ (child hd hs hρ) (H.active ha hρ)).mp ez.symm
      obtain ⟨t,ht,hqt,hpt⟩ := E.directed _ _ hq hp
      have ht' := cond (E := E) hP ht
      have hc' := strengthen fixed (child hd hs hρ) (hd _ hx _ hz)
        (cond (E := E) hP hp) ht' hpt hc
      exact (bad ⟨t,⟨ht',hqt⟩,z,hz,hc'⟩).elim
    · have hm := (lift_mem E _ _).mpr hz
      rw [← he] at hm
      obtain ⟨ρ,r,hr,hρ,ez⟩ := (H.members ha _).mp hm
      obtain ⟨p,hp,hc⟩ := (ih z hz ρ (child hd hs hρ) (H.active ha hρ)).mp ez
      obtain ⟨s,hs',hqs,hrs⟩ := E.directed _ _ hq hr
      obtain ⟨t,ht,hst,hpt⟩ := E.directed _ _ hs' hp
      have ht' := cond (E := E) hP ht
      have hc' := strengthen fixed (child hd hs hρ) (hd _ hx _ hz)
        (cond (E := E) hP hp) ht' hpt hc
      exact (bad ⟨t,⟨ht',sub_trans (M := E.ground) hqs hst⟩,ρ,r,
        cond (E := E) hP hr,hρ,sub_trans (M := E.ground) hrs hst,hc'⟩).elim
  · rintro ⟨p,hp,hc⟩
    have step := (fixed _ _ _ hs hx (cond (E := E) hP hp)).mp hc
    apply E.extension.laws.ext
    intro y
    constructor
    · intro hy
      obtain ⟨ρ,r,hr,hρ,rfl⟩ := (H.members ha _).mp hy
      obtain ⟨q,hq,hpq,hrq⟩ := E.directed _ _ hp hr
      obtain ⟨t,ht,z,hz,hc'⟩ := generic_left (E := E) (T := T) (ρ := ρ) (x := x) hP hq
        (fun s hqs => step.1 _ _ _ (cond (E := E) hP hr) hρ
          ⟨hqs.1,sub_trans (M := E.ground) hpq hqs.2⟩ (sub_trans (M := E.ground) hrq hqs.2))
      have he := (ih _ hz _ (child hd hs hρ) (H.active ha hρ)).mpr ⟨t,ht,hc'⟩
      exact (E.membership _ _).mpr ⟨_,hz,he.symm⟩
    · intro hy
      obtain ⟨z,hz,rfl⟩ := (E.membership _ _).mp hy
      obtain ⟨t,ht,ρ,r,hr,hρ,hrt,hc'⟩ := generic_right (E := E) hP hp (fun q => step.2 z q hz)
      exact (H.members ha _).mpr ⟨ρ,r,E.weaker _ _ ht ((hP _).mp hr) hrt,hρ,
        (ih _ hz _ (child hd hs hρ) (H.active ha hρ)).mpr ⟨t,ht,hc'⟩⟩

theorem check_truth (hs : E.ground.mem σ D) (ha : Active E d σ)
    (hx : E.ground.mem x D) : Comparison E T v σ x := by
  let i := E.includeGround
  obtain ⟨B,hB⟩ := separate (dFailure (M := E.extension))
    (push (i D) (push d (push E.generic (push (i T) fun _ => v)))) (i D)
  have bad (z) : E.extension.mem (i z) B ↔ E.ground.mem z D ∧
      ∃ ρ, E.ground.mem ρ D ∧ Active E d ρ ∧ ¬Comparison E T v ρ z := by
    rw [hB]
    refine and_congr (lift_mem E _ _) ?_
    constructor
    · rintro ⟨a,hd',ha',hf⟩
      obtain ⟨ρ,hρ,rfl⟩ := (E.membership _ _).mp hd'
      exact ⟨_,hρ,ha',mt (H.agreement ha' T z).mpr hf⟩
    · rintro ⟨ρ,hρ,ha',hf⟩
      exact ⟨_,(lift_mem E _ _).mpr hρ,ha',mt (H.agreement ha' T z).mp hf⟩
  by_contra hn
  have hne : B ≠ E.extension.empty := by
    have hm := (bad x).mpr ⟨hx,σ,hs,ha,hn⟩
    intro e
    exact E.extension.laws.empty_spec _ (e ▸ hm)
  obtain ⟨a,hab,hmin⟩ := E.extension.laws.foundation B hne
  obtain ⟨z,hz,rfl⟩ := (E.membership _ _).mp (((hB a).mp hab).1)
  obtain ⟨ρ,hρ,ha',hf⟩ := ((bad z).mp hab).2
  apply hf
  apply comparison_step (E := E) hP hd fixed H hρ ha' hz
  intro y hy τ hτ ht
  by_contra hnot
  exact hmin _ ((lift_mem E _ _).mpr hy) ((bad y).mpr ⟨hd _ hz _ hy,τ,hτ,ht,hnot⟩)

end IU16410.NameProof
