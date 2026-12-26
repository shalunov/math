import IU222Cap
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

variable {I F i u a H r d : M.obj}

theorem tail_count (c : CountableIn M I) (F : M.obj) : CountableIn M (diff M I F) :=
  countable_sub c (fun _ h => ((diff_spec _ _ _ _).mp h).1)

theorem splice_flip (h : FlipPair M (diff M I F) r u) (s : M.obj) :
    FlipPair M I (splice M I F s r) (splice M I F s u) := by
  intro j hj
  rw [splice_at hj,splice_at hj]
  split
  · exact ⟨0,fun _ _ => rfl⟩
  next e => exact h j ((diff_spec _ _ _ _).mpr ⟨hj,e⟩)

theorem flip_draw (h : FlipPair M I r u) (a : M.obj) : draw M I a r = draw M I a u :=
  draw_congr (fun i hi => tail_degree (h i hi))

/-- On every frozen section the conditional degree set is finite, and
    contained in the output on a typical common tail. -/
theorem finite_section (m : FairFacts M) (c : CountableIn M I) (h : FiniteOutput M I H)
    (F a r : M.obj) :
    ∃ C, FiniteIn M C ∧
      (∀ x : Real M, M.mem (degree x) C ↔ Lives M I F a H r (degree x)) ∧
      Typical M (diff M I F) (fun t => M.sub C (Output M I a H (splice M I F r t))) := by
  obtain ⟨C,e⟩ := conditional_set M I F (diff M I F) a H (draw M F a r)
  have z := finite_conditional (C:=C) m (tail_count c F)
    (fun t => Output M I a H (splice M I F r t)) (by unfold Output; fb222)
    (fun _ => (h _ (draw_degrees M I a _)).1)
    (fun _ _ _ _ b => by unfold Output; rw [flip_draw (splice_flip b r)])
    (fun d hd => (conditional_iff _ _ _ _ _ _ _ _).mp ((e d).mp hd).2)
  exact ⟨C,z.1,fun x => (e _).trans ⟨And.right,fun t => ⟨⟨x,rfl⟩,t⟩⟩,z.2⟩

theorem direct_included (m : FairFacts M) (c : CountableIn M I) (h : FiniteOutput M I H)
    (f : Head M I F) (a : M.obj) : Typical M I (Included M I F a H) := by
  apply (section_iff m.sections c f.1 (diff_spec M I F)
    (P:=Included M I F a H) (by apply d_included <;> fo)).mpr
  apply typical_all
  intro r _
  obtain ⟨C,_,e,k⟩ := finite_section m c h F a r
  exact k.imp (fun t _ b x l => b _ ((e x).mpr ((lives_keep f.1 r t _ _ _).mp l)))

theorem erase_partition (f : Head M I F) (p : M.mem i F) :
    M.sub (diff M I F) (diff M I (erase M F i)) ∧
    Complement M (diff M I (erase M F i)) (diff M I F) (single M i) := by
  constructor
  · intro z h
    obtain ⟨u,v⟩ := (diff_spec _ _ _ _).mp h
    exact (diff_spec _ _ _ _).mpr ⟨u,fun b => v ((erase_spec _ _ _ _).mp b).1⟩
  intro z
  rw [single_mem,diff_spec,erase_spec,diff_spec]
  constructor
  · rintro rfl
    exact ⟨⟨f.1 _ p,fun b => b.2 rfl⟩,fun b => b.2 p⟩
  · rintro ⟨⟨u,v⟩,k⟩
    exact byContradiction fun ne => k ⟨u,fun h => v ⟨h,ne⟩⟩

theorem nested_splice (p : M.mem i F) (r t b : M.obj) :
    splice M I (erase M F i) r
      (splice M (diff M I (erase M F i)) (diff M I F) t b) =
    splice M I (erase M I i) (splice M I F r t) b := by
  apply rows_eq (spliced _ _ _ _ _) (spliced _ _ _ _ _)
  intro j hj
  rw [splice_at hj,splice_at hj]
  by_cases e : M.mem j (erase M F i)
  · obtain ⟨hf,ne⟩ := (erase_spec _ _ _ _).mp e
    rw [ite_eq_left e,ite_eq_left ((erase_spec _ _ _ _).mpr ⟨hj,ne⟩),splice_at hj,ite_eq_left hf]
  rw [ite_eq_right e,splice_at ((diff_spec _ _ _ _).mpr ⟨hj,e⟩),diff_spec,erase_spec]
  by_cases hf : M.mem j F
  · have q : j = i := byContradiction fun n => e ((erase_spec _ _ _ _).mpr ⟨hf,n⟩)
    rw [ite_eq_right (fun h => h.2 hf),ite_eq_right (fun h => h.2 q)]
  · have ne : j ≠ i := fun q => hf (q.symm ▸ (by assumption : M.mem i F))
    rw [ite_eq_left (show M.mem j I ∧ ¬ M.mem j F from ⟨hj,hf⟩),
      ite_eq_left (show M.mem j I ∧ j ≠ i from ⟨hj,ne⟩),splice_at hj,ite_eq_right hf]

theorem section_meet (m : FairFacts M) (c : CountableIn M I) (f : Head M I F)
    (p : M.mem i F) (a H r d : M.obj) :
    Lives M I (erase M F i) a H r d ↔ Typical M (diff M I F)
      (fun t => Lives M I (erase M I i) a H (splice M I F r t) d) := by
  obtain ⟨u,v⟩ := erase_partition f p
  have e := M.ext _ _ (fun j => (diff_spec M I (erase M I i) j).trans
    ((omitted (f.1 i p) (show Complement M I (single M i) (erase M I i) from diff_spec _ _ _) j).symm))
  rw [Lives,conditional_iff]
  apply Iff.trans (section_iff m.sections (tail_count c _) u v (P:=fun b =>
    M.mem d (Output M I a H (splice M I (erase M F i) r b))) (by unfold Output; fb222))
  apply typical_congr
  intro t _
  rw [Lives,e,conditional_iff]
  exact typical_congr (fun b _ => by rw [nested_splice p])

theorem direct_shrink (m : FairFacts M) (c : CountableIn M I) (h : FiniteOutput M I H)
    (f : Head M I F) (a i : M.obj) : Typical M I (Shrink M I F a H i) := by
  by_cases p : M.mem i F
  · apply (section_iff m.sections c f.1 (diff_spec M I F)
      (P:=Shrink M I F a H i) (by apply d_shrink <;> fo)).mpr
    apply typical_all
    intro r _
    obtain ⟨C,b,e,_⟩ := finite_section m c h F a r
    let P := fun d t => Lives M I (erase M I i) a H (splice M I F r t) d
    have z : Typical M (diff M I F) (fun t => ∀ d, M.mem d C →
        P d t → Lives M I (erase M F i) a H r d) := by
      apply m.simultaneous (tail_count c _) (finite_countable b)
      · unfold P; fb222
      intro d _
      rcases m.zero_one (tail_count c _) (P d) (by unfold P; fb222)
          (fun t w _ _ fl => by
            have eq := flip_draw (I:=erase M I i) (r:=splice M I F r t) (u:=splice M I F r w)
              (fun j hj => splice_flip fl r j ((erase_spec _ _ _ _).mp hj).1) a
            unfold P Lives
            rw [eq]) with y|y
      · exact typical_all (fun _ _ _ => (section_meet m c f p a H r d).mpr y)
      · exact y.subset (fun _ _ v => byContradiction (fun n => v (fun h => (n h).elim)))
    apply z.imp
    intro t _ law _ x dF dI
    have aF := head_erase f i
    have eq : draw M (erase M F i) a (splice M I F r t) = draw M (erase M F i) a r := by
      apply draw_congr
      intro j hj
      rw [splice_at (aF.1 _ hj),ite_eq_left ((erase_spec _ _ _ _).mp hj).1]
    unfold Lives
    rw [eq]
    exact law _ ((e x).mpr ((lives_keep f.1 r t _ _ _).mp dF)) dI
  · exact typical_all (fun _ _ z => (p z).elim)

variable {A₀ : M.obj}
theorem good_typical (m : FairFacts M) (s : FiniteSlices M) (c : CountableIn M I)
    (h : FiniteOutput M I H) (l : RepresentsOutput M I a H A₀) (z : Captured M I A₀) :
    Typical M I (Good M I a H) := by
  apply typical_pair (finite_capture h l z)
  apply typical_pair (delete_all m s c h a)
  apply all_heads m c
  · repeat' first | with_reducible apply d_included | with_reducible apply d_outside |
      with_reducible apply d_shrink | fo1
  intro F hf
  have inc := direct_included m c h hf a
  apply typical_pair inc
  apply m.simultaneous c c
  · repeat' first | with_reducible apply d_outside | with_reducible apply d_shrink | fo1
  intro i hi
  exact typical_pair (outside_at m c h hf inc hi) (direct_shrink m c h hf a i)

end IU222FO
