import IU881LineTranslate
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

def linePull (a w b : N M) (X : M.obj) :=
  tapeSet M (fun x => M.mem (lineTranslate a w b x).v X)

theorem line_pull_mem (a w b : N M) (X : M.obj) (x : Real M) :
    M.mem x.v (linePull a w b X) ↔ M.mem (lineTranslate a w b x).v X :=
  tapeSet_real (P:=fun z => M.mem (lineTranslate a w b z).v X)
    (fun v => (translateV a w b v).v.mem (V.const _)) x

theorem translate_preimage {g : M.obj} (a b : N M) (s : 0 < w)
    (h : ∀ x : Real M, read M g x.v = (lineTranslate a w b x).v)
    (t : b = 0 ∨ b = 1) (k : N M) (x : Real M) :
    IU882.inv M (IU882.C M) g (TapeCylinder M k x) =
      TapeCylinder M k (lineTranslate a w (toggleBit b) x) := by
  apply M.ext
  intro z
  rw [IU882.inv_spec,tapeCylinder_spec k (lineTranslate a w (toggleBit b) x)]
  apply and_congr_right
  intro hz
  obtain ⟨y,rfl⟩ := (IU882.C_spec _).mp hz
  rw [h,tapeCylinder_spec,view_eq,view_eq,and_iff_right ((IU882.C_spec _).mpr ⟨_,rfl⟩)]
  constructor
  · intro v
    have p := translate_prefix a (toggleBit b) s v
    rwa [translate_inverse a s t] at p
  intro v
  have p := translate_prefix a b s v
  have r := translate_inverse a s (toggle_valid b) x
  rw [toggle_invol t] at r
  rwa [r] at p

theorem translate_law (m : NativeFair M μ) (a : N M) (s : 0 < w) (t : b = 0 ∨ b = 1) :
    ∃ g, Maps M (IU882.C M) (IU882.C M) g ∧
      (∀ x : Real M, read M g x.v = (lineTranslate a w b x).v) ∧
      (∀ E, ModelOpen M E → ModelOpen M (IU882.inv M (IU882.C M) g E)) ∧
      ∀ E, M.mem E (ActualBorel M) → IU882.inv M (IU882.C M) g E = linePull a w b E ∧
        M.mem (linePull a w b E) (ActualBorel M) ∧ read M μ (linePull a w b E) = read M μ E := by
  obtain ⟨g,v,c,h⟩ := continuous_tape_graph (F:=lineTranslate a w b)
    (translateV a w b (RV.view (V.root M))) (fun k => ⟨k,fun _ _ => translate_prefix a b s⟩)
  obtain ⟨ν,f,r⟩ := continuous_probability v c m.1
  have eq : ν = μ := by
    apply probability_eq_of_cylinders f m.1
    intro k x
    rw [r _ (native_borel_cylinder _ _),translate_preimage a b s h t]
    exact orbit_fair_cylinders m _ _ _
  refine ⟨g,v,h,c,fun E e => ?_⟩
  have u : IU882.inv M (IU882.C M) g E = linePull a w b E := by
    apply M.ext
    intro z
    rw [IU882.inv_spec,linePull,tapeSet_mem (P:=fun x => M.mem (lineTranslate a w b x).v E)
      (fun x => (translateV a w b x).v.mem (V.const _))]
    apply and_congr_right
    intro hz
    obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp hz
    rw [h,view_eq]
  exact ⟨u,u ▸ preim_borel v c e,by rw [← u,← r _ e,eq]⟩

def translationCore (a w b : N M) :=
  TapeMeet M (comparisonCore d)
    (ClopenDiff M (IU882.C M) (tapeSet M (endlessCarry a w b)))

theorem translation_full (ad : AD M) (a b : N M) (s : 0 < w) (t : b = 0 ∨ b = 1) :
    fullEvent M d.μ (translationCore d a w b) :=
  full_meet_event d.m (comparison_core_full d ad) (full_not_zero d.m (endless_zero d.m a s t))

theorem translation_comparison (a b : N M) (s : 0 < w) (x : Real M)
    (h : M.mem x.v (translationCore d a w b)) :
    M.mem (lineTranslate a w b x).v (comparisonCore d) ∧
    IU222FO.TailEq x (lineTranslate a w b x) ∧
    degree (join d.p x) = degree (join d.p (lineTranslate a w b x)) ∧
    CutSummable M (tapeDistance d x (lineTranslate a w b x)) := by
  rw [translationCore,tapeMeet_spec,clopenDiff_spec,tapeSet_real (endless_test _ _ _).code] at h
  have g := translate_tail a b s x h.2.2
  refine ⟨comparison_core_closed d h.1 g,g,?_,prefix_comparison d _ _ h.1 g⟩
  rw [← IU862.Native.join_degree_spec,← IU862.Native.join_degree_spec,IU222FO.tail_degree g]

end IU881.Freeze
