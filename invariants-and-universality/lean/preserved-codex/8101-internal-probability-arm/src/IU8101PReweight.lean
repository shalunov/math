import IU8101PMixture
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {μ U W Y d c R J K : M.obj}

theorem row_bound (p : Polish M Y d c R) (m : ChartLaw (space M Y d) μ)
    (u : Event (space M Y d) U) : M.sub (read M μ U) (CutOne M) := by
  rw [←lifted_coded p μ u]
  exact probability_cut_bounded (lifted_law p m) (coded_native p u)

theorem row_split (p : Polish M Y d c R) (m : ChartLaw (space M Y d) μ)
    (u : Event (space M Y d) U) (w : Event (space M Y d) W) :
    read M μ W = CutAdd M (read M μ (TapeMeet M W U))
      (read M μ (TapeMeet M W (ClopenDiff M Y U))) := by
  have a := event_meet w u
  have b := event_meet w (diff_event (B:=space M Y d) (E:=Y)
    (open_event (fun _ h => h) (fun _ _ => ⟨0,fun x _ => x.property⟩)) u)
  rw [←lifted_coded p μ a,←lifted_coded p μ b,←lifted_coded p μ w,
    ←probability_add_two (lifted_law p m) (coded_native p a) (coded_native p b)]
  · apply congrArg
    apply M.ext
    intro x
    simp only [tapeUnion_spec,coded_spec,tapeMeet_spec,clopenDiff_spec]
    exact ⟨fun ⟨e,t⟩ => (Classical.em (M.mem (point M Y d c x) U)).elim (fun z => .inl ⟨e,t,z⟩)
      (fun z => .inr ⟨e,t,w.1 _ t,z⟩),fun e => e.elim (fun t => ⟨t.1,t.2.1⟩) (fun t => ⟨t.1,t.2.1⟩)⟩
  intro x h
  simp only [coded_spec,tapeMeet_spec,clopenDiff_spec] at h
  exact h.2.2.2.2 h.1.2.2

theorem add_vanish (k : M.mem K (NumberCuts M)) (j : M.mem J (NumberCuts M)) :
    CutAdd M K J = M.empty ↔ K = M.empty ∧ J = M.empty := by
  constructor
  · intro e
    have a := cut_add_increasing k j
    have b := cut_add_increasing j k
    rw [e] at a
    rw [cutAdd_comm j k,e] at b
    exact ⟨M.ext _ _ fun x => ⟨a x,fun h => (M.empty_spec _ h).elim⟩,
      M.ext _ _ fun x => ⟨b x,fun h => (M.empty_spec _ h).elim⟩⟩
  rintro ⟨rfl,rfl⟩
  exact cut_add_zero (numerical_zero M)

theorem mul_vanish (k : M.mem K (NumberCuts M)) (j : M.mem J (NumberCuts M)) (p : PositiveCut M K) :
    CutMul M K J = M.empty ↔ J = M.empty := by
  apply not_iff_not.mp
  change CutMul M K J ≠ M.empty ↔ J ≠ M.empty
  rw [←positive_iff,←positive_iff,mul_positive k j,and_iff_right p]

def density (M : Model.{u}) (μ U K : M.obj) := CutMul M K (reciprocal M (read M μ U))

theorem vDensity {μ U K : Γ → M.obj} (m : V A μ) (u : V A U) (k : V A K) :
    V A (fun t => density M (μ t) (U t) (K t)) :=
  vCutOp true k (vReciprocal (m.rd u))

theorem density_props (p : Polish M Y d c R) (m : ChartLaw (space M Y d) μ)
    (u : Event (space M Y d) U) (n : PositiveCut M (read M μ U))
    (k : M.mem K (NumberCuts M)) (a : PositiveCut M K) :
    M.mem (density M μ U K) (NumberCuts M) ∧ PositiveCut M (density M μ U K) ∧
    CutMul M (density M μ U K) (read M μ U) = K := by
  have v := m.cuts _ u
  have y := reciprocal_identity v (row_bound p m u) n
  have b := cutMul_mem k (reciprocal_mem (read M μ U))
  have e : CutMul M (density M μ U K) (read M μ U) = K := by
    rw [density,cut_mul_assoc k (reciprocal_mem _) v,y,cut_mul_one k]
  exact ⟨b,((mul_positive b v).mp (by change PositiveCut M (CutMul M (density M μ U K) (read M μ U));rwa [e])).1,e⟩

def tilt (M : Model.{u}) (Y μ U K J : M.obj) :=
  blend M μ U (ClopenDiff M Y U) (density M μ U K) (density M μ (ClopenDiff M Y U) J)

theorem vTilt {Y μ U K J : Γ → M.obj} (y : V A Y) (m : V A μ) (u : V A U) (k : V A K) (j : V A J) :
    V A (fun t => tilt M (Y t) (μ t) (U t) (K t) (J t)) :=
  vBlend m u (vClopenDiff y u) (vDensity m u k) (vDensity m (vClopenDiff y u) j)

theorem tilt_law (p : Polish M Y d c R) (m : ChartLaw (space M Y d) μ)
    (u : Event (space M Y d) U) (n : PositiveCut M (read M μ U))
    (r : PositiveCut M (read M μ (ClopenDiff M Y U)))
    (k : M.mem K (NumberCuts M)) (a : PositiveCut M K)
    (j : M.mem J (NumberCuts M)) (b : PositiveCut M J) (w : CutAdd M K J = CutOne M) :
    let ν := tilt M Y μ U K J
    ChartLaw (space M Y d) ν ∧ read M ν (ClopenDiff M Y U) = J ∧
      ∀ W, Event (space M Y d) W → (read M μ W = M.empty ↔ read M ν W = M.empty) := by
  have v := diff_event (B:=space M Y d) (E:=Y)
    (open_event (fun _ h => h) (fun _ _ => ⟨0,fun x _ => x.property⟩)) u
  obtain ⟨f,fp,fx⟩ := density_props p m u n k a
  obtain ⟨g,gp,gx⟩ := density_props p m v r j b
  refine ⟨blend_law m u v f g (by rw [fx,gx,w]),?_,?_⟩
  · have t : TapeMeet M (ClopenDiff M Y U) U = M.empty := by
      apply M.ext
      intro x
      rw [tapeMeet_spec,clopenDiff_spec]
      exact iff_of_false (fun h => h.1.2 h.2) (M.empty_spec x)
    have q : TapeMeet M (ClopenDiff M Y U) (ClopenDiff M Y U) = ClopenDiff M Y U :=
      M.ext _ _ fun x => (tapeMeet_spec _ _ _).trans ⟨And.left,fun h => ⟨h,h⟩⟩
    rw [tilt,blend_read m v,t,q,m.empty,cut_mul_zero f,gx,cutAdd_comm (numerical_zero M) j,cut_add_zero j]
  intro W z
  have l := m.cuts _ (event_meet z u)
  have y := m.cuts _ (event_meet z v)
  rw [tilt,blend_read m z,row_split p m u z,add_vanish l y,
    add_vanish (cutMul_mem f l) (cutMul_mem g y),mul_vanish f l fp,mul_vanish g y gp]

end IU8101.FO.Probability
