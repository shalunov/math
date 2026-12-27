import IU862Full
import IU862PointMass
import IU862ClosedBank
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

theorem closed_bank_of_no_positive_complement {μ E : M.obj} (ad : AD M)
    (m : BorelProbability M μ)
    (h : ∀ K, M.mem K (ActualBorel M) → ModelOpen M (ClopenDiff M (C M) K) →
      read M μ K ≠ M.empty → ¬ M.sub K (ClopenDiff M (C M) E)) :
    ∀ q : QPos M, QLt q (qOne M) →
      ∃ K, M.mem K (ActualBorel M) ∧ ModelOpen M (ClopenDiff M (C M) K) ∧
        M.sub K E ∧ M.sub (RationalCut M q) (read M μ K) := by
  let laws := repeatGraph M μ
  have p := repeated_probabilities m
  have b : BorelProbability M (read M laws (0 : N M).v) := by
    rw [repeatGraph_read]; exact m
  obtain ⟨f,g,c,r⟩ := first_row_marginal ad p b
  rw [repeatGraph_read] at r
  let A := inv M (C M) f E
  let B := inv M (C M) f (ClopenDiff M (C M) E)
  have z : OuterCandidate M (ProductClopen M laws) B = M.empty := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨K,k,o,w,s⟩ := positive_projected ad p g c r ne
    exact h K k o w s
  have un : TapeUnion M A B = C M := by
    apply M.ext
    intro x
    rw [tapeUnion_spec,inv_spec,inv_spec,clopenDiff_spec]
    refine ⟨fun t => t.elim And.left And.left,fun hx => ?_⟩
    by_cases e : M.mem (read M f x) E
    · exact .inl ⟨hx,e⟩
    · exact .inr ⟨hx,g.2 x hx,e⟩
  have cnt := numeric_product_content p
  have bound := outer_cover_binary cnt (inv_sub (C M) f E) (inv_sub (C M) f (ClopenDiff M (C M) E))
  rw [un,z,cut_add_zero (outer_candidate_mem _ _),outer_agrees_clopen cnt (clopen_full M),cnt.2.2.1] at bound
  intro q l
  have a : cutHas (OuterCandidate M (ProductClopen M laws) A) q :=
    bound _ ((rationalCut_has _ _).mpr l)
  obtain ⟨K,k,o,s,v⟩ := compact_inner_from_internal_AD p ad bounded_cut_cancel (inv_sub _ _ _) a
  obtain ⟨H,u,j,e⟩ := closed_image ((actualBorel_spec _).mp k).1 o g c
  refine ⟨H,u,j,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (e y).mp hy
    exact ((inv_spec _ _ _ _).mp (s _ hx)).2
  · rw [r _ u]
    have inc : M.sub K (inv M (C M) f H) :=
      fun x hx => (inv_spec _ _ _ _).mpr ⟨((inv_spec _ _ _ _).mp (s _ hx)).1,(e _).mpr ⟨x,hx,rfl⟩⟩
    have t := probability_mono (actual_borel_product_probability ad p).1 k (preim_borel g c u) inc
    exact fun x hx => t _ (v _ hx)

theorem compact_in_full {μ B : M.obj} (ad : AD M)
    (m : BorelProbability M μ) (b : M.mem B (ActualBorel M)) (v : read M μ B = CutOne M) :
    ∃ K, M.mem K (ActualBorel M) ∧ ModelOpen M (ClopenDiff M (C M) K) ∧
      read M μ K ≠ M.empty ∧ M.sub K B := by
  obtain ⟨K,k,o,w,s⟩ := closed_alternative ad m B
  refine ⟨K,k,o,w,s.resolve_right (fun t => ?_)⟩
  have e := probability_mono m k ((actualBorel_sigma M).2.2.1 _ b) t
  rw [complementary_zero m b v] at e
  exact w (M.ext _ _ fun i => ⟨e i,fun l => (M.empty_spec i l).elim⟩)

def PositiveImages (M : Model.{u}) (μ W : M.obj) : Prop :=
  ∀ K, M.mem K (ActualBorel M) → ModelOpen M (ClopenDiff M (C M) K) →
    read M μ K ≠ M.empty → Big M W (fun d => ∃ x : Real M, M.mem x.v K ∧ degree x = d)

theorem positive_images_of_representation {μ W : M.obj} (m : BorelProbability M μ)
    (w : Ultra M (Deg M) W) (r : RowRepresentsDegreeLaw M μ W) : PositiveImages M μ W := by
  intro K k _ p
  apply represented_row_positive_degree_image m w r k
  exact byContradiction (fun ne => p (M.ext _ _ fun x =>
    ⟨fun h => (ne ⟨x,h⟩).elim,fun h => (M.empty_spec x h).elim⟩))

theorem represents_iff_positive_images {μ W : M.obj} (ad : AD M)
    (m : BorelProbability M μ) (w : Ultra M (Deg M) W) :
    RowRepresentsDegreeLaw M μ W ↔ PositiveImages M μ W := by
  refine ⟨positive_images_of_representation m w,fun h A s => ?_⟩
  constructor
  · intro yes
    obtain ⟨E,e⟩ := sep (C M) ((V.degree (RV.view (V.root M))).mem (V.const A))
    have every (K) (k : M.mem K (ActualBorel M)) (o : ModelOpen M (ClopenDiff M (C M) K))
        (ne : read M μ K ≠ M.empty) : ¬ M.sub K (ClopenDiff M (C M) E) := by
      intro sub
      obtain ⟨d,_,⟨x,hx,rfl⟩,u⟩ := w.witness (w.combine (r := fun d =>
        (∃ x : Real M, M.mem x.v K ∧ degree x = d) ∧ M.mem d A) (h K k o ne)
        ((w.big_iff s).mpr yes) (fun _ _ g j => ⟨g,j⟩))
      apply ((clopenDiff_spec _ _ _).mp (sub _ hx)).2
      rw [e,view_eq]
      exact ⟨(C_spec _).mpr ⟨x,rfl⟩,u⟩
    obtain ⟨B,b,v,t⟩ := full_of_closed_bank ad m (closed_bank_of_no_positive_complement ad m every)
    refine ⟨B,b,v,fun x hx => ?_⟩
    have a := ((e _).mp (t _ hx)).2
    rwa [view_eq] at a
  · rintro ⟨B,b,v,t⟩
    obtain ⟨K,k,o,ne,sub⟩ := compact_in_full ad m b v
    apply (w.big_iff s).mp
    apply w.mono (h _ k o ne)
    rintro d _ ⟨x,hx,rfl⟩
    exact t _ (sub _ hx)

end IU862.Native.Bridge
end
