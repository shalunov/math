import IU8101PTensor
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I J μ ν c W E F : M.obj}

theorem values_maps {B : Chart M} (m : ChartLaw B μ) {G : M.obj}
    (g : ∀ i : N M, Event B (read M G i.v)) :
    IU882.Maps M M.omega (NumberCuts M) (Values M μ G) := by
  constructor
  · intro z
    rw [Values,internal_graph_spec ((V.const μ).rd ((V.const G).rd (V.root M))) z]
    refine exists_congr fun i => and_congr_right fun hi => ?_
    exact iff_of_eq (congrArg (fun r => z = M.ordered i r) (values_read μ G ⟨i,hi⟩).symm)
  intro i hi
  rw [values_read _ _ ⟨i,hi⟩]
  exact m.cuts _ (g ⟨i,hi⟩)

theorem scaled_pi {f : M.obj → M.obj} (p : Codes M X Dm C R) (a : M.sub I M.omega)
    (m : ChartLaw (piChart M X Dm M.omega) μ) (n : ChartLaw (piChart M X Dm I) ν)
    (k : M.mem c (NumberCuts M)) (u : M.sub c (CutOne M))
    (v : Internal M f) (g : ∀ T, Event (piChart M X Dm I) T →
      Event (piChart M X Dm M.omega) (back M W f T))
    (cy : ∀ G, Factors M X Dm I G → ∀ l : N M,
      read M μ (back M W f (rect M X I G l)) = CutMul M c (read M ν (rect M X I G l)))
    (e : Event (piChart M X Dm I) E) : read M μ (back M W f E) = CutMul M c (read M ν E) := by
  have o : M.sub M.omega M.omega := fun _ h => h
  refine by_rect (P:=fun T => read M μ (back M W f T) = CutMul M c (read M ν T)) p a
    (fun b => ((V.const μ).rd (backV v _ b)).eq (vCutOp true (V.const c) ((V.const ν).rd b)))
    ?_ cy ?_ ?_ e
  · have b : back M W f M.empty = M.empty := M.ext _ _ fun z =>
      (back_spec v _ _ z).trans (iff_of_false (fun h => M.empty_spec _ h.2) (M.empty_spec z))
    rw [b,m.empty,n.empty,cut_mul_zero k]
  · intro A B x y s d h b
    have sub : M.sub (back M W f B) (back M W f A) := fun z j =>
      (back_spec v _ _ _).mpr (((back_spec v _ _ _).mp j).imp_right (s _))
    have eq : back M W f (ClopenDiff M A B) = ClopenDiff M (back M W f A) (back M W f B) := by
      apply M.ext
      intro z
      simp only [back_spec v,clopenDiff_spec]
      tauto
    have j := g _ y
    have t := g _ d
    have bd := cut_mul_mono_right_slice k (n.cuts _ d) (cutOne_mem M) (pi_bound p a n d)
    rw [cut_mul_one k] at bd
    apply bounded_cancel (m.cuts _ t) (cutMul_mem k (n.cuts _ d)) (m.cuts _ j)
      (pi_bound p o m t) (fun _ l => u _ (bd _ l)) (pi_bound p o m j)
    rw [eq,←pi_diff p o m (g _ x) j sub,h,pi_diff p a n x y s,
      cut_left_distrib k (n.cuts _ d) (n.cuts _ y),b]
  intro G T w t dis j l h
  let H := tab M M.omega (fun i => back M W f (read M G i))
  have r : On M M.omega H ∧ ∀ i, M.mem i M.omega → read M H i = back M W f (read M G i) :=
    tab_spec _ (backV v W ((V.const G).rd (V.root M)))
  have b (i : N M) : Event (piChart M X Dm M.omega) (read M H i.v) := by
    rw [r.2 _ i.ok];exact g _ (t i)
  have hd : DisjointRoster M H := by
    intro i i' l' x y
    rw [r.2 _ i.ok,r.2 _ i'.ok,back_spec v,back_spec v] at y
    exact dis i i' l' _ ⟨y.1.2,y.2.2⟩
  have hj : Joins M H (back M W f T) := by
    intro z
    rw [back_spec v,j]
    exact ⟨fun ⟨a',i,o'⟩ => ⟨i,by rw [r.2 _ i.ok,back_spec v];exact ⟨a',o'⟩⟩,
      fun ⟨i,o'⟩ => by rw [r.2 _ i.ok,back_spec v] at o'; exact ⟨o'.1,i,o'.2⟩⟩
  rw [m.sum H _ r.1 b (g _ l) hd hj,n.sum G _ w t l dis j]
  apply countable_cut_sum_scale (values_maps n t) (values_maps m b) k
  intro i
  rw [values_read,values_read,r.2 _ i.ok,h]

theorem event_meet {B : Chart M} (e : Event B E) (f : Event B F) : Event B (TapeMeet M E F) := by
  have s : M.sub (TapeMeet M E F) B.box := fun _ k => e.1 _ ((tapeMeet_spec _ _ _).mp k).1
  refine ⟨s,fun S σ => ?_⟩
  obtain ⟨U,u,b⟩ := e.2 S σ
  obtain ⟨V,v,c⟩ := f.2 S σ
  refine ⟨_,⟨s,σ.inter _ _ u v _ s ?_⟩,fun _ => Iff.rfl⟩
  exact fun x => (tapeMeet_spec _ _ _).trans (and_congr (b x).symm (c x).symm)

def cylinder (M : Model.{u}) (X I U : M.obj) :=
  back M (Part M X M.omega) (rest M I) U

theorem rest_internal (M : Model.{u}) (I : M.obj) : Internal M (rest M I) :=
  fun v => restV (V.const _) v

theorem cylinder_event (a : M.sub I M.omega) (e : Event (piChart M X Dm I) E) :
    Event (piChart M X Dm M.omega) (cylinder M X I E) := by
  let r := restrictMap X Dm a
  refine ⟨fun _ h => ((back_spec (rest_internal M I) _ _ _).mp h).1,fun S σ => ?_⟩
  obtain ⟨U,u,b⟩ := r.preimage e.2 S σ
  refine ⟨U,u,fun x => (b x).trans ?_⟩
  exact ((back_spec (rest_internal M I) _ E x.val).trans (and_iff_right x.property)).symm

def cross (M : Model.{u}) (X I J U V : M.obj) :=
  TapeMeet M (cylinder M X I U) (cylinder M X J V)

theorem cross_back (X I J U V : M.obj) :
    cross M X I J U V = back M (cylinder M X I U) (rest M J) V := by
  apply M.ext
  intro x
  rw [cross,tapeMeet_spec,cylinder,cylinder,back_spec (rest_internal _ _),
      back_spec (rest_internal _ _),back_spec (rest_internal _ _),back_spec (rest_internal _ _)]
  tauto

theorem cross_event (a : M.sub I M.omega) (b : M.sub J M.omega)
    (e : Event (piChart M X Dm I) E) (f : Event (piChart M X Dm J) F) :
    Event (piChart M X Dm M.omega) (cross M X I J E F) :=
  event_meet (cylinder_event a e) (cylinder_event b f)

end IU8101.FO.Probability
