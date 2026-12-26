import IU881Compress
/-! The countable-avoidance obstruction of §8.8.1. This works for
each internal h; h need not lift to a real-valued map on representatives. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i : Γ → N M}


def avoids (M : Model.{u}) (h j p : M.obj) :=
  ∀ t, below M t (first M p) → read M (second M p) j ≠ read M h t

def allowed (M : Model.{u}) (J h j : M.obj) :=
  cut M (source M J) (avoids M h j)

theorem mem_allowed (J h j p : M.obj) :
    M.mem p (allowed M J h j) ↔ M.mem p (source M J) ∧ avoids M h j p := by
  apply mem_cut
  unfold avoids
  repeat' first | with_reducible apply belowD | with_reducible apply firstV
                | with_reducible apply secondV | fo1

theorem allowed_sub (J h j : M.obj) : M.sub (allowed M J h j) (source M J) :=
  fun _ ht => ((mem_allowed _ _ _ _).mp ht).1

theorem avoid_section (ad : AD M) {h J j : M.obj} (hh : Maps M (degrees M) (degrees M) h)
    (hj : M.mem j J) (b : M.obj) (y : Real M) :
    Fair M fun z => M.mem (M.ordered (degree y) (vector M J b z)) (allowed M J h j) := by
  obtain ⟨L,e⟩ := below_list ad hh y
  apply (Slots.avoid_list L (asN M j)).mono
  intro z hz
  rw [mem_allowed]
  refine ⟨in_cross (in_degrees _) (vector_in _ _ _),?_⟩
  unfold avoids
  rw [fst_pair,snd_pair,vector_get _ _ hj]
  intro t ht he
  have u : below M (degree (row M z (asN M j))) (read M h t) := by
    rw [← he,below_deg]; exact join_r _ _
  obtain ⟨i,w⟩ := e t ht _ u
  exact hz i w

theorem allowed_full (ad : AD M) {h J j : M.obj} (hh : Maps M (degrees M) (degrees M) h)
    (hj : M.mem j J) (b : M.obj) :
    M.mem (allowed M J h j) (outer M J b) :=
  (mem_outer _ _ _).mpr ⟨allowed_sub _ _ _,zeroTape M,fun y _ => avoid_section ad hh hj b y⟩

def front (M : Model.{u}) (I f : M.obj) :=
  graphOn M (source M I) (fun p => first M (read M f p))

theorem front_maps {I J f : M.obj} (hf : Maps M (source M I) (source M J) f) :
    Maps M (source M I) (degrees M) (front M I f) := by
  apply maps_graph (firstV ((V.const _).rd (V.root _)))
  intro p hp
  obtain ⟨x,y,hx,_,e⟩ := (mem_cross _ _ _).mp (hf.2 _ hp)
  rw [e,fst_pair]; exact hx

theorem front_read {I p : M.obj} (f : M.obj) (hp : M.mem p (source M I)) :
    read M (front M I f) p = first M (read M f p) :=
  rd_graph (firstV ((V.const _).rd (V.root _))) hp

def strip (M : Model.{u}) (J B : M.obj) :=
  cut M (source M J) fun p => M.mem (first M p) B

theorem mem_strip (J B p : M.obj) :
    M.mem p (strip M J B) ↔ M.mem p (source M J) ∧ M.mem (first M p) B :=
  mem_cut _ ((firstV (V.root M)).mem (V.const _)) _

theorem strip_sub (J B : M.obj) : M.sub (strip M J B) (source M J) :=
  fun _ hp => ((mem_strip _ _ _).mp hp).1

theorem strip_law (proper : ¬ Fair M (fun _ => False)) {B : M.obj}
    (hB : M.sub B (degrees M)) (J b : M.obj) :
    M.mem B (martin M) ↔ M.mem (strip M J B) (outer M J b) := by
  rw [mem_martin,and_iff_right hB,mem_outer,and_iff_right (strip_sub J B)]
  apply cone_congr; intro d hd
  constructor
  · intro h
    exact (fair_true M).mono fun z _ => (mem_strip _ _ _).mpr
      ⟨in_cross hd (vector_in _ _ _),by rw [fst_pair]; exact h⟩
  · intro h
    apply Classical.byContradiction; intro e
    exact proper (h.mono fun z hz => e (by
      have r := ((mem_strip _ _ _).mp hz).2
      rwa [fst_pair] at r))

theorem front_law (proper : ¬ Fair M (fun _ => False)) {I J a b f : M.obj}
    (hf : Maps M (source M I) (source M J) f)
    (law : ∀ B, M.sub B (source M J) →
      (M.mem B (outer M J b) ↔ M.mem (pull M (source M I) f B) (outer M I a))) :
    ∀ B, M.sub B (degrees M) → (M.mem B (martin M) ↔
        M.mem (pull M (source M I) (front M I f) B) (outer M I a)) := by
  intro B hB
  rw [strip_law proper hB J b,law _ (strip_sub _ _)]
  apply iff_of_eq; apply congrArg (fun S => M.mem S (outer M I a))
  apply M.ext; intro p
  rw [mem_pull,mem_pull]
  apply and_congr_right; intro hp
  rw [front_read _ hp,mem_strip,and_iff_right (hf.2 _ hp)]

theorem leading_of_reduction (ad : AD M) {I J a b f : M.obj}
    (hf : Maps M (source M I) (source M J) f)
    (law : ∀ B, M.sub B (source M J) →
      (M.mem B (outer M J b) ↔ M.mem (pull M (source M I) f B) (outer M I a))) :
    cones M (fun d => Fair M fun z => below M d (first M (output M I a f d z))) := by
  by_cases e : Fair M (fun _ => False)
  · exact ⟨zeroTape M,fun _ _ => e.mono fun _ u => u.elim⟩
  obtain ⟨c,hc⟩ := leading_dominates ad (front_maps hf) (front_law e hf law)
  refine ⟨c,fun x hx => (hc x hx).mono fun z hz => ?_⟩
  unfold output at *
  rwa [front_read f (in_cross (in_degrees x) (vector_in I a z))] at hz

theorem cones_inter {p q : M.obj → Prop} (hp : cones M p) (hq : cones M q) :
    cones M (fun d => p d ∧ q d) := by
  obtain ⟨r,hr⟩ := hp
  obtain ⟨s,hs⟩ := hq
  exact ⟨join r s,fun x hx => ⟨hr _ ((join_l _ _).trans hx),hs _ ((join_r _ _).trans hx)⟩⟩

/-- Every actual reducing function and every internal coordinate.
All quantifiers are over the same model as the source and target. -/
theorem exclude_leader_only (ad : AD M) {I J a b f : M.obj}
    (hf : Maps M (source M I) (source M J) f)
    (law : ∀ B, M.sub B (source M J) →
      (M.mem B (outer M J b) ↔ M.mem (pull M (source M I) f B) (outer M I a)))
    (j : M.obj) (hj : M.mem j J) (h : M.obj) (hh : Maps M (degrees M) (degrees M) h) :
    cones M (fun d => Fair M fun z =>
      read M (second M (output M I a f d z)) j ≠ read M h d) := by
  have t := (law _ (allowed_sub J h j)).mp (allowed_full ad hh hj b)
  obtain ⟨c,hc⟩ := cones_inter (leading_of_reduction ad hf law) ((mem_outer _ _ _).mp t).2
  refine ⟨c,fun x hx => ?_⟩
  obtain ⟨u,v⟩ := hc x hx
  apply (u.inter v).mono; intro z hz
  exact ((mem_allowed _ _ _ _).mp ((mem_pull _ _ _ _).mp hz.2).2).2 _ hz.1
end IU881
