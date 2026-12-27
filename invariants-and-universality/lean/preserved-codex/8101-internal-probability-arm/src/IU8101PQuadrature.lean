import IU8101PMesh
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I J μ ν ξ ζ E : M.obj}

def Approx (M : Model.{u}) (x y b r : M.obj) :=
  M.sub x y ∧ M.sub y (CutAdd M x (CutMul M b r))

theorem approx_merge {x y b u v d r : M.obj}
    (i : M.mem x (NumberCuts M)) (j : M.mem y (NumberCuts M)) (k : M.mem b (NumberCuts M))
    (l : M.mem u (NumberCuts M)) (m : M.mem v (NumberCuts M)) (n : M.mem d (NumberCuts M))
    (a : M.mem r (NumberCuts M)) (s : Approx M x y b r) (t : Approx M u v d r) :
    Approx M (CutAdd M x u) (CutAdd M v y) (CutAdd M d b) r := by
  rw [cutAdd_comm m j,cutAdd_comm n k]
  refine ⟨cut_add_mono i l j m s.1 t.1,?_⟩
  have h := cut_add_mono j m (cutAdd_mem i (cutMul_mem k a)) (cutAdd_mem l (cutMul_mem n a)) s.2 t.2
  rw [←cut_add_assoc (cutAdd_mem i (cutMul_mem k a)) l (cutMul_mem n a),
    cut_add_rotate i (cutMul_mem k a) l,cut_add_assoc (cutAdd_mem i l) (cutMul_mem k a) (cutMul_mem n a)] at h
  rw [cutMul_comm (cutAdd_mem k n) a,cut_left_distrib a k n,cutMul_comm a k,cutMul_comm a n]
  exact h

theorem approxD {x y b : Γ → M.obj} (v : V A x) (w : V A y) (g : V A b) (r : M.obj) :
    D A (fun z => Approx M (x z) (y z) (b z) r) := by
  apply D.and
  · apply D.all
    exact ((V.last _).mem v.up).imp ((V.last _).mem w.up)
  apply D.all
  exact ((V.last _).mem w.up).imp ((V.last _).mem (vCutOp false v.up (vCutOp true g.up (V.const _))))

def lowerSum (M : Model.{u}) (B ξ : M.obj) (f : M.obj → M.obj) (r : QPos M) :=
  SumTo M (steps M B ξ f r) r.den

theorem lowerSum_bounds (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (a : Split M I J) (m : ProductLaw M X Dm μ M.omega ν)
    (h : ProductLaw M X Dm μ I ξ) (t : ProductLaw M X Dm μ J ζ)
    (e : Event (piChart M X Dm M.omega) E) (r : QPos M) :
    let L := lowerSum M (Part M X I) ξ (mass M X I J ζ E) r
    M.mem L (NumberCuts M) ∧ M.sub L (read M ν E) ∧
      M.sub (read M ν E) (CutAdd M L (RationalCut M r)) := by
  let f := mass M X I J ζ E
  let B := Part M X I
  let T := low M B f r
  let U := steps M B ξ f r
  have v : Internal M f := mass_internal _ _ _ _ _
  have l : Levels (piChart M X Dm I) f := mass_levels p a t.1 e
  have y (i : N M) : Event (piChart M X Dm I) (T i) := low_event _ v l r i
  have k : IU882.Maps M M.omega (NumberCuts M) U := steps_maps h.1 v l r
  let P := fun i : N M => Approx M (SumTo M U i) (read M ν (portion M X I (T i) E))
    (read M ξ (T i)) (RationalCut M r)
  have d : D (base M) (fun z => P (asN M z)) := by
    have i := Num.norm (V.root M)
    have w := vLow B v r i
    exact approxD (vSumTo (V.const U) i) ((V.const ν).rd (vPortion X I w (V.const E)))
      ((V.const ξ).rd w) _
  have z : P 0 := by
    unfold P
    rw [sumTo_zero k]
    have b := cutMul_mem (h.1.cuts _ (y 0)) (rationalCut_mem r)
    refine ⟨fun _ u => (M.empty_spec _ u).elim,?_⟩
    rw [cutAdd_comm (numerical_zero M) b,cut_add_zero b]
    apply fubini_upper ad p s a m h t e (y 0) r
    intro x hx
    apply sub_rational (mass_bounds p a t.1 e ⟨x,(y 0).1 _ hx⟩).1
    exact fun g => ((low_spec _ v _ _ _).mp hx).2
      ((numerical_cut_congr (mass_bounds p a t.1 e ⟨x,(y 0).1 _ hx⟩).1 (scale_zero r)).mpr g)
  have step (i : N M) (ih : P i) : P (S i) := by
    have q : M.sub (T i) (T (S i)) :=
      low_mono (piChart M X Dm I) v (fun x b => (mass_bounds p a t.1 e ⟨x,b⟩).1) r i
    have o := diff_event (y (S i)) (y i)
    unfold P
    rw [sumTo_succ k,portion_add p a.1 m.1 e (y (S i)) (y i) q,
      pi_diff p a.1 h.1 (y (S i)) (y i) q]
    exact approx_merge (sumTo_mem k i) (m.1.cuts _ (portion_event a.1 (y i) e)) (h.1.cuts _ (y i))
      (k.2 _ i.ok) (m.1.cuts _ (portion_event a.1 o e)) (h.1.cuts _ o) (rationalCut_mem r) ih
      (band_bounds ad p s a m h t e r i)
  have b : T r.den = B :=
    low_last (piChart M X Dm I) v (fun x w => (mass_bounds p a t.1 e ⟨x,w⟩).2) r
  have q : portion M X I B E = E := by
    apply M.ext
    intro x
    rw [portion_spec]
    exact ⟨fun w => w.2,fun w => ⟨⟨e.1 _ w,rest_mem a.1 (e.1 _ w)⟩,w⟩⟩
  have top : read M ξ B = CutOne M := h.1.one
  have j := D.ind (r:=P) d z step r.den
  unfold P Approx at j
  rw [b,q,top,cutMul_comm (cutOne_mem M) (rationalCut_mem r),cut_mul_one (rationalCut_mem r)] at j
  exact ⟨sumTo_mem k _,j⟩

end IU8101.FO.Probability
