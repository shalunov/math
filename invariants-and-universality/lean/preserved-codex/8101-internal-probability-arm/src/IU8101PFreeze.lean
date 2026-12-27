import IU8101PErgodic
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R E U K I J H x y μ ν ξ ζ : M.obj}

theorem swap_split (a : Split M I J) : Split M J I := by
  refine ⟨tail_sub a,fun i => ?_⟩
  rw [a.2]
  exact ⟨fun h => ⟨a.1 _ h,fun z => z.2 h⟩,fun t => by by_contra g;exact t.2 ⟨t.1,g⟩⟩

theorem patch_restrict (a : Split M I J) (z x : M.obj) :
    patch M I (rest M J z) x = patch M I z x := by
  apply On.ext (patch_spec _ _ _ _).1 (patch_spec _ _ _ _).1
  intro i hi
  rw [(patch_spec _ _ _ _).2 _ hi,(patch_spec _ _ _ _).2 _ hi]
  by_cases b : M.mem i I
  · rw [ite_eq_left b,ite_eq_left b]
  rw [ite_eq_right b,ite_eq_right b,(rest_spec _ _ _).2 _ ((a.2 _).mpr ⟨hi,b⟩)]

theorem patch_any (a : M.sub I M.omega) (b : M.mem y (Part M X M.omega)) (r : M.mem x (Part M X I)) :
    M.mem (patch M I y x) (Part M X M.omega) ∧ rest M I (patch M I y x) = x := by
  have w := join_product (opposite a) r (rest_mem (tail_sub (opposite a)) b)
  rw [patch_restrict (opposite a)] at w
  exact ⟨w.1,w.2.1⟩

def frozen (M : Model.{u}) (X I U x : M.obj) :=
  Chart.part M (Part M X M.omega) fun z => M.mem (patch M I z x) U

theorem frozen_spec (X I U x z : M.obj) :
    M.mem z (frozen M X I U x) ↔ M.mem z (Part M X M.omega) ∧ M.mem (patch M I z x) U :=
  Chart.part_spec ((patchV I (V.const x) (V.root M)).mem (V.const _)) _

theorem frozenV (X I U : M.obj) {x : Γ → M.obj} (v : V A x) :
    V A (fun t => frozen M X I U (x t)) :=
  vPart (V.const _) ((patchV I v.up.up (V.last _)).mem (V.const _))

theorem frozen_eq (a : Split M I J) (X U x : M.obj) :
    frozen M X I U x = cylinder M X J (sectionAt M X I J U x) := by
  apply M.ext
  intro z
  rw [frozen_spec,cylinder,back_spec (rest_internal _ _),section_spec,patch_restrict a]
  exact and_congr_right fun b => (and_iff_right (rest_mem (tail_sub a) b)).symm

theorem frozen_event (p : Codes M X Dm C R) (a : M.sub I M.omega)
    (e : Event (piChart M X Dm M.omega) U) (hx : M.mem x (Part M X I)) :
    Event (piChart M X Dm M.omega) (frozen M X I U x) := by
  rw [frozen_eq (opposite a)]
  exact cylinder_event (tail_sub (opposite a)) (section_event p (opposite a) e hx)

theorem frozen_value (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (a : Split M I J) (m : ProductLaw M X Dm μ M.omega ν)
    (h : ProductLaw M X Dm μ I ξ) (t : ProductLaw M X Dm μ J ζ)
    (e : Event (piChart M X Dm M.omega) U) (hx : M.mem x (Part M X I)) :
    read M ν (frozen M X I U x) = read M ζ (sectionAt M X I J U x) := by
  rw [frozen_eq a,cylinder_value p s (swap_split a) m t h (section_event p a e hx)]

theorem all_frozen_null (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (a : M.sub I M.omega) (m : ProductLaw M X Dm μ M.omega ν)
    (e : Event (piChart M X Dm M.omega) U)
    (v : ∀ x, M.mem x (Part M X I) → read M ν (frozen M X I U x) = M.empty) :
    read M ν U = M.empty := by
  have b := opposite a
  have h := product_law ad p s b.1
  have t := product_law ad p s (tail_sub b)
  by_contra l
  have d := (fubini_positive ad p s b m h t e).mp ((positive_iff _).mpr l)
  have z := (section_law_graph p b t.1 e).2
  have eq : positiveHeads M X I (ClopenDiff M M.omega I)
      (arrayLaw M X Dm C μ (ClopenDiff M M.omega I)) U = M.empty := by
    apply M.ext
    intro x
    rw [z.2]
    exact iff_of_false (fun ⟨u,o⟩ => (positive_iff _).mp o
      ((frozen_value p s b m h t e u).symm.trans (v _ u))) (M.empty_spec _)
  rw [eq,h.1.empty] at d
  exact (positive_iff _).mp d rfl

theorem frozen_nested (a : M.sub H I) (X U x y : M.obj) :
    frozen M X I (frozen M X H U y) x =
    Chart.part M (Part M X M.omega) (fun z =>
      M.mem (patch M I z x) (Part M X M.omega) ∧ M.mem (patch M I z (rest M I (patch M H x y))) U) := by
  have q (z) : patch M H (patch M I z x) y = patch M I z (rest M I (patch M H x y)) := by
    apply On.ext (patch_spec _ _ _ _).1 (patch_spec _ _ _ _).1
    intro i hi
    rw [(patch_spec _ _ _ _).2 _ hi,(patch_spec _ _ _ _).2 _ hi,(patch_spec _ _ _ _).2 _ hi]
    by_cases v : M.mem i I
    · rw [ite_eq_left v,ite_eq_left v,(rest_spec _ _ _).2 _ v,(patch_spec _ _ _ _).2 _ hi]
    rw [ite_eq_right v,ite_eq_right v,ite_eq_right (fun b => v (a _ b))]
  apply M.ext
  intro z
  rw [frozen_spec,frozen_spec,q]
  exact (Chart.part_spec
    (((patchV I (V.const x) (V.root M)).mem (V.const _)).and
      ((patchV I (V.const _) (V.root M)).mem (V.const _))) z).symm

theorem earlier_frozen_null (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (a : M.sub I M.omega) (m : ProductLaw M X Dm μ M.omega ν)
    (e : Event (piChart M X Dm M.omega) U)
    (v : ∀ x, M.mem x (Part M X I) → read M ν (frozen M X I U x) = M.empty)
    (l : M.sub H I) (b : M.mem y (Part M X H)) : read M ν (frozen M X H U y) = M.empty := by
  have d : M.sub H M.omega := fun _ j => a _ (l _ j)
  apply all_frozen_null ad p s a m (frozen_event p d e b)
  intro z hz
  let w := rest M I (patch M H z y)
  have u : M.mem w (Part M X I) := by
    refine (mem_part _ _ _ _).mpr ⟨(rest_spec _ _ _).1,fun i hi => ?_⟩
    unfold w
    rw [(rest_spec _ _ _).2 _ hi,(patch_spec _ _ _ _).2 _ (a _ hi)]
    by_cases k : M.mem i H
    · rw [ite_eq_left k];exact ((mem_part _ _ _ _).mp b).2 _ k
    rw [ite_eq_right k];exact ((mem_part _ _ _ _).mp hz).2 _ hi
  have q : frozen M X I (frozen M X H U y) z = frozen M X I U w := by
    rw [frozen_nested l]
    apply M.ext
    intro r
    rw [frozen_spec]
    apply Iff.trans (Chart.part_spec
      (((patchV I (V.const z) (V.root M)).mem (V.const _)).and
      ((patchV I (V.const w) (V.root M)).mem (V.const _))) r)
    exact and_congr_right fun k => and_iff_right (patch_any a k hz).1
  rw [q,v _ u]

end IU8101.FO.Probability
