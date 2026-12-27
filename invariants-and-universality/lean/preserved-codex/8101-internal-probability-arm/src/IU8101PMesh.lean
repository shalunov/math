import IU8101PUpper
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I J μ ν ξ ζ E : M.obj} {f : M.obj → M.obj}

def low (M : Model.{u}) (B : M.obj) (f : M.obj → M.obj) (r : QPos M) (i : N M) :=
  Chart.part M B fun x => ¬ cutHas (f x) (scaleBy r i)

theorem low_spec (B : M.obj) (v : Internal M f) (r : QPos M) (i : N M) (x : M.obj) :
    M.mem x (low M B f r i) ↔ M.mem x B ∧ ¬ cutHas (f x) (scaleBy r i) :=
  Chart.part_spec ((V.const _).mem (v (V.root M))).neg _

theorem vLow (B : M.obj) (v : Internal M f) (r : QPos M) {i : Γ → N M} (u : Num A i) :
    V A (fun t => low M B f r (i t)) := by
  apply vPart (V.const _)
  exact ((((numTimes (Num.const r.num) u.up.up.s).cp (Num.const r.den)).v).mem (v (V.last _))).neg

theorem low_event (B : Chart M) (v : Internal M f) (b : Levels B f) (r : QPos M) (i : N M) :
    Event B (low M B.box f r i) := event_cut
      ((b.atLevel v (cp (scaleBy r i).num (scaleBy r i).den)).neg)

def band (M : Model.{u}) (B : M.obj) (f : M.obj → M.obj) (r : QPos M) (i : N M) :=
  ClopenDiff M (low M B f r (S i)) (low M B f r i)

def steps (M : Model.{u}) (B ξ : M.obj) (f : M.obj → M.obj) (r : QPos M) :=
  tab M M.omega fun x =>
    CutMul M (read M ξ (band M B f r (asN M x))) (RationalCut M (scaleBy r (asN M x)))

theorem steps_spec (B ξ : M.obj) (v : Internal M f) (r : QPos M) :
    On M M.omega (steps M B ξ f r) ∧ ∀ i : N M, read M (steps M B ξ f r) i.v =
      CutMul M (read M ξ (band M B f r i)) (RationalCut M (scaleBy r i)) := by
  have i := Num.norm (V.root M)
  have y := tab_spec M.omega (vCutOp true ((V.const ξ).rd
    (vClopenDiff (vLow B v r i.s) (vLow B v r i))) (vScaledCut r i))
  refine ⟨y.1,fun j => ?_⟩
  unfold steps band
  rw [y.2 _ j.ok,asN_v]

theorem steps_maps {B : Chart M} (m : ChartLaw B ξ) (v : Internal M f)
    (b : Levels B f) (r : QPos M) :
    IU882.Maps M M.omega (NumberCuts M) (steps M B.box ξ f r) := by
  refine ⟨(steps_spec _ _ v r).1,fun i hi => ?_⟩
  rw [(steps_spec _ _ v r).2 ⟨i,hi⟩]
  exact cutMul_mem (m.cuts _ (diff_event (low_event B v b r _) (low_event B v b r _))) (rationalCut_mem _)

theorem low_mono (B : Chart M) (v : Internal M f)
    (c : ∀ x, M.mem x B.box → M.mem (f x) (NumberCuts M)) (r : QPos M) (i : N M) :
    M.sub (low M B.box f r i) (low M B.box f r (S i)) := by
  intro x
  rw [low_spec _ v,low_spec _ v]
  have g := (qEq_lt_right (scale_succ r i)).mpr (q_lt_add_left _ _)
  exact fun k => ⟨k.1,fun y => k.2 (numerical_cut_down (c x k.1) y g)⟩

theorem low_last (B : Chart M) (v : Internal M f)
    (c : ∀ x, M.mem x B.box → M.sub (f x) (CutOne M)) (r : QPos M) :
    low M B.box f r r.den = B.box := by
  apply M.ext
  intro x
  rw [low_spec _ v]
  refine ⟨And.left,fun h => ⟨h,fun k => ?_⟩⟩
  have q := (rationalCut_has _ _).mp (c x h _ k)
  exact qLt_irrefl _ (qLt_trans q (scale_above_one r))

theorem band_bounds (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (a : Split M I J) (m : ProductLaw M X Dm μ M.omega ν)
    (h : ProductLaw M X Dm μ I ξ) (t : ProductLaw M X Dm μ J ζ)
    (e : Event (piChart M X Dm M.omega) E) (r : QPos M) (i : N M) :
    let B := Part M X I
    let f := mass M X I J ζ E
    let U := band M B f r i
    let v := read M (steps M B ξ f r) i.v
    let y := read M ν (portion M X I U E)
    M.sub v y ∧ M.sub y (CutAdd M v (CutMul M (read M ξ U) (RationalCut M r))) := by
  let f := mass M X I J ζ E
  have v : Internal M f := mass_internal _ _ _ _ _
  have l := mass_levels p a t.1 e
  have b (n : N M) : Event (piChart M X Dm I) (low M (Part M X I) f r n) := low_event _ v l r n
  let U := band M (Part M X I) f r i
  have u : Event (piChart M X Dm I) U := diff_event (b _) (b _)
  change M.sub (read M (steps M (Part M X I) ξ f r) i.v) (read M ν (portion M X I U E)) ∧
    M.sub (read M ν (portion M X I U E)) (CutAdd M (read M (steps M (Part M X I) ξ f r) i.v)
      (CutMul M (read M ξ U) (RationalCut M r)))
  rw [(steps_spec _ _ v r).2]
  constructor
  · apply fubini_lower ad p s a m h t e U u _ (rationalCut_mem _)
    intro x y
    have q := u.1 _ y
    apply rational_sub (mass_bounds p a t.1 e ⟨x,q⟩).1
    by_contra z
    exact ((clopenDiff_spec _ _ _).mp y).2 ((low_spec _ v _ _ x).mpr ⟨q,z⟩)
  have g := fubini_upper ad p s a m h t e u (scaleBy r (S i)) (by
    intro x y
    apply sub_rational (mass_bounds p a t.1 e ⟨x,u.1 _ y⟩).1
    exact ((low_spec _ v _ _ _).mp ((clopenDiff_spec _ _ _).mp y).1).2)
  rw [rationalCut_congr (scale_succ r i),←cut_add_rational,
    cut_left_distrib (h.1.cuts _ u) (rationalCut_mem _) (rationalCut_mem _)] at g
  exact g

end IU8101.FO.Probability
