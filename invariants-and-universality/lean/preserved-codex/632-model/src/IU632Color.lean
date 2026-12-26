import IU632Space
import IU632Reps
import IU632Compose

/-! The Chan–Meehan coloring as a membership graph on unordered triples. -/
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

def ColorSpec (M : Model.{u}) (t c : M.obj) := ∃ x y z : Real M,
    Reps t x y z ∧ c = orbit (P x y z)

def color (M : Model.{u}) (t : M.obj) := pick M.empty (ColorSpec M t)

theorem v_color (M : Model.{u}) : V (base M) (color M) := by
  apply V.pick (r:=ColorSpec M) (V.const _)
  unfold ColorSpec Reps Apart
  simp only [← cls_eq]
  repeat' first | with_reducible apply v_cls | with_reducible apply v_orbit
                | with_reducible apply fnP | fo5

theorem color_eq {t : M.obj} {x y z : Real M} (h : Reps t x y z) :
    color M t = orbit (P x y z) := by
  apply pick_spec (p:=ColorSpec M t) ⟨x,y,z,h,rfl⟩
  rintro c ⟨u,v,w,k,rfl⟩
  exact (orbit_eq (insideP _ _ _) (insideP _ _ _) (admissibleP h.1)).mpr (reps_congr k h)

theorem color_graph (M : Model.{u}) :
    ∃ g, graph M.mem g (triple M.mem (quot M)) (fun a => M.mem a (space M)) ∧
      ∀ t, triple M.mem (quot M) t → app M.mem g t (color M t) := by
  obtain ⟨T,hT⟩ := tripleSet (M:=M) (quot M)
  have ty (t) (h : M.mem t T) : M.mem (color M t) (space M) := by
    obtain ⟨x,y,z,k⟩ := triple_reps ((hT _).mp h)
    exact (mem_space _ _).mpr ⟨_,insideP x y z,admissibleP k.1,color_eq k⟩
  have he : (fun t => M.mem t T) = triple M.mem (quot M) := funext fun t => propext (hT t)
  obtain ⟨g,hg,h⟩ := graph_exists_on T (B:=fun a => M.mem a (space M)) (v_color M) ty
  rw [he] at hg
  exact ⟨g,hg,fun t ht => h t ((hT t).mpr ht)⟩

/-- All tree-containing subfamilies share one graph. -/
theorem tree_color (M : Model.{u}) :
    ∃ g, graph M.mem g (triple M.mem (quot M)) (fun a => M.mem a (space M)) ∧
    ∀ s, sub M.mem s (quot M) → ContainsTree (M:=M) (M.sUnion s) →
      ∀ c, M.mem c (space M) → ∃ t, triple M.mem s t ∧ app M.mem g t c := by
  obtain ⟨g,hg,e⟩ := color_graph M
  refine ⟨g,hg,?_⟩
  intro s hs ht c hc
  obtain ⟨p,hp,ha,rfl⟩ := (mem_space _ _).mp hc
  obtain ⟨t,kt,x,y,z,k,rfl⟩ := realize_reps hs ht hp ha
  rw [← color_eq k]
  exact ⟨t,kt,e t ⟨fun a h => hs a (kt.1 a h),kt.2⟩⟩

end InvariantsUniversality.Chapter6.InternalJ
