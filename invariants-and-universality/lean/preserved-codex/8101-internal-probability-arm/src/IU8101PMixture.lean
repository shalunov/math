import IU8101PAddSeries
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {μ U Ts W Y d c R J K : M.obj} {B : Chart M}

def lawDomain (M : Model.{u}) (μ : M.obj) :=
  pick M.empty (fun Z => ∀ x, M.mem x Z ↔ M.mem (M.ordered x (read M μ x)) μ)

theorem vLawDomain {μ : Γ → M.obj} (m : V A μ) : V A (fun t => lawDomain M (μ t)) := by
  apply V.pick (V.const _)
  apply D.all
  let x := V.last A.up
  exact (x.mem (V.last _).up).iff ((x.ord (m.up.up.rd x)).mem m.up.up)

theorem domain_event (m : ChartLaw B μ) (x : M.obj) : M.mem x (lawDomain M μ) ↔ Event B x := by
  have h (z) : M.mem (M.ordered z (read M μ z)) μ ↔ Event B z := by
    rw [m.graph]
    exact ⟨fun ⟨u,b,e⟩ => (op_inj e).1.symm ▸ b,fun b => ⟨z,b,rfl⟩⟩
  let P := fun z => M.mem (M.ordered z (read M μ z)) μ
  have a : D (base M) P := ((V.root M).ord ((V.const μ).rd (V.root M))).mem (V.const μ)
  obtain ⟨S,s⟩ := sep (M.power B.box) a
  have j (z) : M.mem z S ↔ P z :=
    (s z).trans ⟨And.right,fun w => ⟨(M.power_spec _ _).mpr ((h z).mp w).1,w⟩⟩
  have e : lawDomain M μ = S := pick_spec (p:=fun Z => ∀ z, M.mem z Z ↔ P z) j
    (fun T t => M.ext T S fun z => (t z).trans (j z).symm)
  rw [e];exact (j x).trans (h x)

def blend (M : Model.{u}) (μ U Ts K J : M.obj) :=
  tab M (lawDomain M μ) fun W =>
    CutAdd M (CutMul M K (read M μ (TapeMeet M W U))) (CutMul M J (read M μ (TapeMeet M W Ts)))

theorem vBlend {μ U Ts K J : Γ → M.obj} (m : V A μ) (u : V A U) (v : V A Ts) (k : V A K) (j : V A J) :
    V A (fun t => blend M (μ t) (U t) (Ts t) (K t) (J t)) :=
  vTab (vLawDomain m) (vCutOp false
    (vCutOp true k.up.up.up (m.up.up.up.rd (vTapeMeet (V.last _) u.up.up.up)))
    (vCutOp true j.up.up.up (m.up.up.up.rd (vTapeMeet (V.last _) v.up.up.up))))

theorem blend_spec (μ U Ts K J : M.obj) : On M (lawDomain M μ) (blend M μ U Ts K J) ∧
    ∀ W, M.mem W (lawDomain M μ) → read M (blend M μ U Ts K J) W =
      CutAdd M (CutMul M K (read M μ (TapeMeet M W U))) (CutMul M J (read M μ (TapeMeet M W Ts))) :=
  tab_spec _ (vCutOp false
    (vCutOp true (V.const _) ((V.const _).rd (vTapeMeet (V.root M) (V.const _))))
    (vCutOp true (V.const _) ((V.const _).rd (vTapeMeet (V.root M) (V.const _)))))

theorem blend_read (m : ChartLaw B μ) (w : Event B W) (U Ts K J : M.obj) :
    read M (blend M μ U Ts K J) W =
      CutAdd M (CutMul M K (read M μ (TapeMeet M W U))) (CutMul M J (read M μ (TapeMeet M W Ts))) :=
  (blend_spec _ _ _ _ _).2 _ ((domain_event m _).mpr w)

theorem blend_law (m : ChartLaw B μ) (u : Event B U) (v : Event B Ts)
    (k : M.mem K (NumberCuts M)) (j : M.mem J (NumberCuts M))
    (n : CutAdd M (CutMul M K (read M μ U)) (CutMul M J (read M μ Ts)) = CutOne M) :
    ChartLaw B (blend M μ U Ts K J) := by
  let ν := blend M μ U Ts K J
  have e (W) (w : Event B W) : M.mem (read M ν W) (NumberCuts M) := by
    unfold ν
    rw [blend_read m w]
    exact cutAdd_mem (cutMul_mem k (m.cuts _ (event_meet w u))) (cutMul_mem j (m.cuts _ (event_meet w v)))
  refine ⟨fun t => ?_,e,?_,?_,?_⟩
  · rw [(blend_spec _ _ _ _ _).1 t]
    exact exists_congr fun x => and_congr_left' (domain_event m x)
  · have z : Event B M.empty :=
      open_event (fun _ w => (M.empty_spec _ w).elim) (fun _ w => (M.empty_spec _ w).elim)
    have q (T : M.obj) : TapeMeet M M.empty T = M.empty :=
      M.ext _ _ fun x => (tapeMeet_spec _ _ _).trans ⟨And.left,fun r => (M.empty_spec _ r).elim⟩
    rw [blend_read m z,q,q,m.empty,cut_mul_zero k,cut_mul_zero j,cut_add_zero (numerical_zero M)]
  · have y : Event B B.box := open_event (fun _ h => h) (fun _ _ => ⟨0,fun x _ => B.bound x⟩)
    have q (T) (t : Event B T) : TapeMeet M B.box T = T := M.ext _ _ fun x =>
      (tapeMeet_spec _ _ _).trans ⟨And.right,fun r => ⟨t.1 _ r,r⟩⟩
    rw [blend_read m y,q U u,q Ts v,n]
  intro G Z _ g z d l
  obtain ⟨F,f,y,b⟩ := scaled_trim m u k g z d l
  obtain ⟨H,h,o,r⟩ := scaled_trim m v j g z d l
  have a : IU882.Maps M M.omega (NumberCuts M) (Values M ν G) :=
    maps_of_graph (internal_graph_spec ((V.const ν).rd ((V.const G).rd (V.root M))))
      (fun i hi => e _ (g ⟨i,hi⟩))
  rw [blend_read m z,←b,←r,add_series f h a]
  intro i
  unfold ν
  rw [values_read,y,o,blend_read m (g i)]

end IU8101.FO.Probability
