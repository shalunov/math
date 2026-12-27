import IU225SingleSupport
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Necessity
open IU225.Avoid IU225.Shuffle IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {A B : ListCode M} {a b c d E F H Z : M.obj} {q x y z i j : N M}

open IU225.AEToFull
namespace Chart
open IU222FO
variable {I L t r : M.obj}

/-- Even before individual values can be recovered from their roots,
the set of roots of each value is contained in a finite capturing head. -/
theorem finiteRoots (ad : AD M) (c : CountableIn M I)
    (h : IU222FO.FiniteOutput M I H) (a : M.obj) :
    Typical M I (fun r => ∀ s, M.mem s (family M I a H r) → Head M I s) := by
  have m := fair_facts_of_ad M ad
  obtain ⟨Y,w,k⟩ := real_list_graph h a
  have cov := finite_capture h w (IU223FO.Lists.capture_of_ad ad c Y k)
  have exc : Typical M I (fun r => ∀ F, Head M I F → ∀ i, M.mem i I →
      Outside M I F a H i r) := by
    apply all_heads m c
    · repeat' first | with_reducible apply d_outside | fo1
    intro F hf
    apply m.simultaneous c c
    · apply d_outside <;> fo
    exact fun i hi => outside_at m c h hf (direct_included m c h hf a) hi
  apply (typical_pair cov exc).imp
  intro r _ u s hs
  obtain ⟨d,hd,rfl⟩ := (family_spec _ _ _ _ _ _).mp hs
  obtain ⟨x,rfl⟩ := (h _ (draw_degrees _ _ _ _)).2 d hd
  obtain ⟨F,hf,b⟩ := u.1 _ hd
  have e := support_spec M I a r (degree x)
  refine ⟨fun i hi => ((e i).mp hi).1,fin_sub hf.2 ?_⟩
  intro i hi
  obtain ⟨l,v⟩ := (e i).mp hi
  exact u.2 F hf i l x b v

theorem familyFlip (flip : FlipPair M I r t) (a H : M.obj) :
    family M I a H r = family M I a H t := by
  have e := flip_draw flip a
  have w (d) : support M I a r d = support M I a t d := by
    apply M.ext
    intro i
    rw [support_spec _ _ _ _ _ _,support_spec _ _ _ _ _ _]
    apply and_congr_right
    intro hi
    have q : degree (X M a r i) = degree (X M a t i) :=
      (array_read (drawn M I a r) hi).symm.trans (by rw [e,array_read (drawn M I a t) hi])
    exact ⟨fun ⟨x,hx,u⟩ => ⟨x,hx,(sameDegree q.symm).trans u⟩,
      fun ⟨x,hx,u⟩ => ⟨x,hx,(sameDegree q).trans u⟩⟩
  apply M.ext
  intro s
  rw [family_spec,family_spec]
  unfold Output
  rw [e]
  exact exists_congr fun d => by rw [w d]

/-- All internally finite heads can be tested simultaneously. Their
incidence in the output is fixed without any finite-slice assumption. -/
theorem constantFamily (ad : AD M) (c : CountableIn M I)
    (h : IU222FO.FiniteOutput M I H) (a : M.obj) :
    ∃ L, FiniteIn M L ∧ (∀ s, M.mem s L → Head M I s) ∧
      Typical M I (fun r => family M I a H r = L) := by
  let P := fun s r => M.mem s (family M I a H r)
  have m := fair_facts_of_ad M ad
  have all : Typical M I (fun r => ∀ s, Head M I s → (P s r ↔ Typical M I (P s))) := by
    apply all_heads m c (fun s r => P s r ↔ Typical M I (P s))
    · unfold P; repeat' first | with_reducible apply d_family | fb1
    intro s _
    have alt := m.zero_one c (P s)
      (by unfold P; repeat' first | with_reducible apply d_family | fb1)
      (fun _ _ _ _ f => by unfold P; rw [familyFlip f a H])
    by_cases b : Typical M I (P s)
    · exact b.imp fun _ _ v => iff_of_true v b
    exact (show Typical M I (fun r => ¬ P s r) from
      (alt.resolve_left b).subset (fun _ _ q => byContradiction q)).imp
        fun _ _ v => iff_of_false v b
  have both := typical_pair (finiteRoots ad c h a) all
  obtain ⟨t,_,v⟩ := IU222FO.realize m c both
  refine ⟨_,family_fin h a t,v.1,both.imp ?_⟩
  intro r _ u
  apply M.ext
  exact fun s => ⟨fun k => (v.2 _ (u.1 _ k)).mpr ((u.2 _ (u.1 _ k)).mp k),
    fun k => (u.2 _ (v.1 _ k)).mpr ((v.2 _ (v.1 _ k)).mp k)⟩

end Chart

end IU225.Necessity
