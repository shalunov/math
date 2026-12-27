import IU8101PCompletion
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I J μ ν ξ ζ G E F : M.obj}

theorem positive_iff (c : M.obj) : PositiveCut M c ↔ c ≠ M.empty := by
  constructor
  · rintro ⟨q,h⟩ rfl
    exact M.empty_spec _ h
  intro e
  by_contra b
  exact e (M.ext _ _ fun x => iff_of_false (fun h => b ⟨x,h⟩) (M.empty_spec _))

theorem mul_positive (a : M.mem E (NumberCuts M)) (b : M.mem F (NumberCuts M)) :
    PositiveCut M (CutMul M E F) ↔ PositiveCut M E ∧ PositiveCut M F := by
  constructor
  · rintro ⟨i,g⟩
    have k := ((numerical_cut_spec _).mp (cutMul_mem a b)).1 i g
    have h : cutHas (CutMul M E F) (qRead M i) := by rwa [cutHas,qCode_read k]
    obtain ⟨_,_,l,r,_⟩ := (cutMul_has a b _).mp h
    exact ⟨⟨_,l⟩,⟨_,r⟩⟩
  rintro ⟨⟨x,h⟩,⟨y,k⟩⟩
  have l : cutHas E (qRead M x) := by rwa [cutHas,qCode_read (((numerical_cut_spec _).mp a).1 _ h)]
  have r : cutHas F (qRead M y) := by rwa [cutHas,qCode_read (((numerical_cut_spec _).mp b).1 _ k)]
  exact ⟨_,(cutMul_has a b _).mpr ⟨_,_,l,r,q_half_lt _⟩⟩

theorem pi_union_positive (ad : AD M) (p : Codes M X Dm C R)
    (s : Supplied M X Dm μ) (a : M.sub I M.omega) (m : ProductLaw M X Dm μ I ν)
    (g : ∀ i : N M, Event (piChart M X Dm I) (read M G i.v))
    (e : Event (piChart M X Dm I) E) (j : Joins M G E) :
    PositiveCut M (read M ν E) ↔ ∃ i : N M, PositiveCut M (read M ν (read M G i.v)) := by
  constructor
  · intro y
    rw [product_unique p a m (product_law ad p s a)] at *
    by_contra k
    have t := tab_spec M.omega (backV (proj_internal X Dm C I) (supported M X Dm C)
      ((V.const G).rd (V.root M)))
    let H := tab M M.omega fun i => back M (supported M X Dm C) (projection M X Dm C I) (read M G i)
    have r (i : N M) : read M H i.v =
        back M (supported M X Dm C) (projection M X Dm C I) (read M G i.v) := t.2 _ i.ok
    have b : IU882.Maps M M.omega (ActualBorel M) H := by
      refine ⟨t.1,fun i hi => ?_⟩
      rw [r ⟨i,hi⟩];exact proj_native p a (g ⟨i,hi⟩)
    have z := null_roster ((bank_rows p s).law ad) b (by
      intro i
      have n : ¬ PositiveCut M (read M (arrayLaw M X Dm C μ I) (read M G i.v)) := fun m' => k ⟨i,m'⟩
      rw [positive_iff,not_not,array_read _ _ (g i)] at n
      rwa [r])
    have q : back M (supported M X Dm C) (projection M X Dm C I) E = RosterUnion M H := by
      apply M.ext
      intro x
      rw [back_spec (proj_internal _ _ _ _),j,roster_joins b]
      simp only [r,back_spec (proj_internal X Dm C I)]
      exact ⟨fun ⟨u,i,h⟩ => ⟨i,u,h⟩,fun ⟨i,u,h⟩ => ⟨u,i,h⟩⟩
    rw [positive_iff,array_read _ _ e,q] at y
    exact y z
  rintro ⟨i,b⟩
  rw [positive_iff] at b ⊢
  exact fun h => b (pi_null_sub p a m.1 (g i) e (fun x u => (j x).mpr ⟨i,u⟩) h)

def Detects (M : Model.{u}) (X I J ν ξ ζ E : M.obj) :=
  PositiveCut M (read M ν E) ↔ PositiveCut M (read M ξ (positiveHeads M X I J ζ E))

theorem cross_detects (p : Codes M X Dm C R) (s : Supplied M X Dm μ) (a : Split M I J)
    (m : ProductLaw M X Dm μ M.omega ν) (h : ProductLaw M X Dm μ I ξ)
    (t : ProductLaw M X Dm μ J ζ) (e : Event (piChart M X Dm I) E) (f : Event (piChart M X Dm J) F) :
    Detects M X I J ν ξ ζ (cross M X I J E F) := by
  have z := (section_law_graph p a t.1 (cross_event a.1 (tail_sub a) e f)).2.2
  have u (x : M.obj) : M.mem x (positiveHeads M X I J ζ (cross M X I J E F)) ↔
      M.mem x E ∧ PositiveCut M (read M ζ F) := by
    rw [z]
    by_cases b : M.mem x (Part M X I)
    · rw [and_iff_right b,cross_section a b E f.1]
      by_cases r : M.mem x E
      · rw [ite_eq_left r,and_iff_right r]
      rw [ite_eq_right r,t.1.empty]
      exact iff_of_false (fun ⟨_,w⟩ => M.empty_spec _ w) (fun w => r w.1)
    exact iff_of_false (fun w => b w.1) (fun w => b (e.1 _ w.1))
  unfold Detects
  rw [independent p s a m h t e f,mul_positive (h.1.cuts _ e) (t.1.cuts _ f)]
  by_cases q : PositiveCut M (read M ζ F)
  · have y := M.ext _ _ (fun x => (u x).trans (and_iff_left q))
    rw [y,and_iff_left q]
  have y := M.ext _ M.empty (fun x => (u x).trans (iff_of_false (fun w => q w.2) (M.empty_spec _)))
  rw [y,h.1.empty]
  exact iff_of_false (fun w => q w.2) (fun ⟨_,w⟩ => M.empty_spec _ w)

theorem vPositiveHeads (X I J ζ : M.obj) {U : Γ → M.obj} (v : V A U) :
    V A (fun t => positiveHeads M X I J ζ (U t)) := by
  apply vPart (V.const _)
  apply D.ex
  exact (V.last _).mem (vMass _ _ _ _ v.up.up.up (V.last A.up).up)

theorem union_detects (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (a : Split M I J) (m : ProductLaw M X Dm μ M.omega ν)
    (h : ProductLaw M X Dm μ I ξ) (t : ProductLaw M X Dm μ J ζ)
    (g : ∀ i : N M, Event (piChart M X Dm M.omega) (read M G i.v))
    (e : Event (piChart M X Dm M.omega) E) (j : Joins M G E)
    (d : ∀ i : N M, Detects M X I J ν ξ ζ (read M G i.v)) : Detects M X I J ν ξ ζ E := by
  let H := tab M M.omega fun i => positiveHeads M X I J ζ (read M G i)
  have l (i : N M) : read M H i.v = positiveHeads M X I J ζ (read M G i.v) :=
    (tab_spec M.omega (vPositiveHeads X I J ζ ((V.const G).rd (V.root M)))).2 _ i.ok
  have b (i : N M) : Event (piChart M X Dm I) (read M H i.v) := by
    rw [l];exact (section_law_graph p a t.1 (g i)).2.1
  have r := (section_law_graph p a t.1 e).2
  have y : Joins M H (positiveHeads M X I J ζ E) := by
    intro x
    rw [r.2]
    simp only [l,fun i => (section_law_graph p a t.1 (g i)).2.2 x]
    by_cases u : M.mem x (Part M X I)
    · simp only [u,true_and]
      let K := sectionRoster M X I J G x
      have w := (sectionRoster_spec X I J G x).2
      have k (i : N M) : Event (piChart M X Dm J) (read M K i.v) := by
        unfold K;rw [w];exact section_event p a (g i) u
      have q : Joins M K (sectionAt M X I J E x) := by
        intro z
        unfold K
        rw [section_spec,j]
        simp only [w,section_spec]
        exact ⟨fun ⟨c,i,o⟩ => ⟨i,c,o⟩,fun ⟨i,c,o⟩ => ⟨c,i,o⟩⟩
      rw [pi_union_positive ad p s (tail_sub a) t k (section_event p a e u) q]
      exact exists_congr fun i => by unfold K;rw [w]
    simp only [u,false_and,exists_false]
  unfold Detects
  rw [pi_union_positive ad p s (fun _ q => q) m g e j,pi_union_positive ad p s a.1 h b r.1 y]
  exact exists_congr fun i => by rw [l];exact d i

end IU8101.FO.Probability
