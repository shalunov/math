import FirstJump.TransferReceiver
import FirstJump.EstimateReceiver
import FirstJump.Majorants.ShiftedAdapter

/-! At a fixed high x the almost-everywhere adjoining identity has
a single coded null exception. At the selected inputs use the precise
closed projected class and the two open programs from Condition P. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal RR.Internal.Reading
open FirstJump.Internal.Shifted FirstJump.AttainmentInternal
open FirstJump.Majorants.Internal.L2 (selected_event selected_match)
open FirstJump.Minima.Internal (LexLE)
noncomputable section
namespace FirstJump.ShiftedFacts
universe u
variable {M : Model.{u}} {F : Real M → M.obj}
variable {E : Real M} {d : N M} {f β C τ μ : Real M → Real M}
open Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

theorem small_exceptions (ad : AD M) {P : Real M → Prop} (d : Region M P) (h : AE P) :
    ∃ E, Small E ∧ ∀ r, ¬AllOpen E r → P r := by
  let Q := fun r => ¬P r
  obtain ⟨G,g⟩ := real_choice ad (P:=fun k => Cost Q k)
    (fun i x => IU821FO.costD (F:=fun _ => Q) (fun _ z => (d z).neg) i i x) h
  let n := Num.norm (V.root M)
  obtain ⟨B,z⟩ := mark_set (fun k w => Mark (entry M G k) k w)
    (markD (entryD (V.const _) n.lo) n.lo n.hi)
  refine ⟨B,(small_iff _).mpr ?_,fun r t => byContradiction fun k => t ?_⟩
  · intro k m
    have t : stage B k m = stage (entry M G k) k m := by
      funext x
      simp only [stage,z]
    change stretch (size (stage B k m) m) k ≤ _
    rw [t]
    exact (bound_iff _ _).mp (g k).1 m
  intro j
  obtain ⟨w,l,p⟩ := (g j).2 r k
  exact ⟨w,(z _ _).mpr l,p⟩

theorem adjoins (ad : AD M) (dc : DC M) (map : DegreeMap F)
    (dom : OnCone (Internal.Above F)) (h : Internal.Cofinal (Internal.Tested F)) :
    ModelRecovery.Adjoins F := by
  obtain ⟨b,w⟩ := fair_adjoining ad dc map (TransferReceiver.raises ad map dom h)
  refine ⟨b,fun x l => ?_⟩
  obtain ⟨y,q⟩ := map.2.1 x
  have defn : Region M (Adjoins F x) := fun s => adjoinsD map (RV.const x) s
  obtain ⟨W,k,p⟩ := small_exceptions ad defn (w x l)
  exact ⟨y,W,q,k,fun r v => p r v y q⟩

def sectionK (β C : Real M → Real M) (x z : Real M) := K (β x) (Names (C x)) z

theorem sectionD (h : Selection F E d f β C τ μ) :
    PredicateInModel (sectionK β C) :=
  fun x z => KvarD (h.params.bases.graph x) (h.params.charts.graph x) z

theorem closed (h : Selection F E d f β C τ μ) :
    Compact (fun x _ z => sectionK β C x z) := by
  intro x _ z w
  apply byContradiction
  intro n
  obtain ⟨k,q⟩ := h.params.closed x n
  obtain ⟨a,_,c,p,u,_,v⟩ := w k
  exact q a c u v p

theorem least_iff {A : Real M → Prop} {z : Real M} :
    Least A z ↔ A z ∧ ∀ w, A w → LexLE z w := by
  constructor
  · intro u
    refine ⟨u.1,fun w h i l b => ?_⟩
    exact (Minima.Internal.bit_cases w i).resolve_left
      (fun e => nz (b.symm.trans (u.2 _ w h i (next _) l e)))
  rintro ⟨a,g⟩
  refine ⟨a,fun _ w h i _ l b => ?_⟩
  exact (Minima.Internal.bit_cases z i).resolve_right
    (fun e => nz ((g w h i l e).symm.trans b))

theorem least (h : Selection F E d f β C τ μ) (x : Real M) :
    Least (sectionK β C x) (μ x) :=
  least_iff.mpr (h.params.decode x).2.2

theorem same (h : Selection F E d f β C τ μ) :
    OnCone (fun x => degree (f x) = degree x) := by
  obtain ⟨b,u⟩ := h.params.selected.same
  exact ⟨b,fun x p => (u x p).symm⟩

theorem random (h : Selection F E d f β C τ μ) (x : Real M) :
    MartinLof (f x) (μ x) := by
  obtain ⟨_,_,_,u,_⟩ := h.params.condition x
  rw [(h.params.decode x).1]
  exact u

def condition (β C τ μ : Real M → Real M) (d : N M) (x r : Real M) :=
  ConditionP (β x) (C x) (μ x) (τ x) r d

theorem predicate (h : Selection F E d f β C τ μ) : PredicateInModel (condition β C τ μ d) :=
  fun x r => conditionD (h.params.bases.graph x) (h.params.charts.graph x)
    (h.params.minima.graph x) (h.params.shifts.graph x) r (Num.const d)

theorem difference (h : Selection F E d f β C τ μ) (x : Real M) {r s : Real M}
    (p : Row (β x) (C x) (μ x) r (lo d) s) (n : N M) {A : Real M}
    (t : ∀ w, OpenAt A n w ↔ level (join r s) (lo (lo d)) n w) :
    OpenAt A n (μ x) ∧
      ∀ j, Thin (fun u => OpenAt A n u ∧ ¬ selected_event β C d n x s (μ x) u) j := by
  obtain ⟨k,q,_⟩ := p.2 n
  refine ⟨(t _).mpr k,fun j => (q j).sub ?_⟩
  exact fun w v g => v.2 ((selected_match h x s r p n w).mpr (g ((t w).mp v.1)))

end FirstJump.ShiftedFacts
