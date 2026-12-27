import IU862LiftCutCore
import IU862BridgeNat

/-! Convert the native fraction, cut and internal series tests to the
membership language of the arbitrary-law diagonal theorem. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

local infixl:70 " *ₘ " => times
local infixl:65 " +ₘ " => plus

open IU822Internal IU822Internal.DiagProb

theorem cut_fraction (x y : N M) (h : 0 < y) : fraction x.v y.v := by
  refine ⟨nat_iff.mpr x.ok,nat_iff.mpr y.ok,fun hy => ?_⟩
  exact ne_of_lt h (N.ext (zero_iff.mp hy)).symm

theorem unpack_fraction {x y : M.obj} (f : fraction x y) :
    ∃ i j : N M, x = i.v ∧ y = j.v ∧ 0 < j := by
  let j : N M := ⟨y,nat_iff.mp f.2.1⟩
  refine ⟨⟨x,nat_iff.mp f.1⟩,j,rfl,rfl,?_⟩
  rcases zle j with e|p
  · exact (f.2.2 (zero_iff.mpr (congrArg N.v e.symm))).elim
  · exact p

theorem cut_ratio (x y i j : N M) :
    ratioLT x.v y.v i.v j.v ↔ x *ₘ j < i *ₘ y := by
  constructor
  · rintro ⟨u,v,a,b,h⟩
    rw [(mul_iff x j).mp a,(mul_iff i y).mp b] at h
    exact h
  · exact fun h => ⟨_,_,(mul_iff x j).mpr rfl,(mul_iff i y).mpr rfl,h⟩

theorem cut_app (A : M.obj) (x y : N M) :
    app (liftCut M A) x.v y.v ↔ marked A x y := app_iff

theorem liftCut_unit {A : M.obj} (a : M.mem A (NumberCuts M)) (ha : M.sub A (CutOne M)) :
    unitCut (liftCut M A) := by
  constructor
  · intro p hp
    obtain ⟨x,y,hx,hy,rfl⟩ := (prodObj_spec _ _ _).mp ((liftCut_spec _ _).mp hp).1
    let i : N M := ⟨x,hx⟩
    let j : N M := ⟨y,hy⟩
    have m : marked A i j := hp
    exact ⟨i.v,j.v,ordered_iff.mpr rfl,cut_fraction i j ((marked_iff a i j).mp m).1,
      marked_le_one a ha m⟩
  · intro x y f
    obtain ⟨i,j,rfl,rfl,hj⟩ := unpack_fraction f
    rw [cut_app]
    constructor
    · intro hi
      obtain ⟨_,q,hq,h⟩ := (marked_iff a i j).mp hi
      exact ⟨q.num.v,q.den.v,cut_fraction _ _ q.den_pos,
        (cut_app _ _ _).mpr ((marked_pos a q).mpr hq),(cut_ratio _ _ _ _).mpr h⟩
    · rintro ⟨u,v,fr,hv,lt⟩
      obtain ⟨k,l,rfl,rfl,hl⟩ := unpack_fraction fr
      have t := (cut_ratio i j k l).mp lt
      rcases zle k with e|pk
      · subst k
        rw [zero_mul] at t
        exact (lt0 _ t).elim
      let q : QPos M := ⟨k,l,pk,hl⟩
      exact (marked_iff a _ _).mpr ⟨hj,q,(marked_pos a q).mp ((cut_app _ _ _).mp hv),t⟩

theorem liftCut_one (M : Model.{u}) :
    rationalValue (liftCut M (CutOne M)) (1 : N M).v (1 : N M).v := by
  refine ⟨liftCut_unit (cutOne_mem M) (fun _ h => h),cut_fraction _ _ (next 0),?_⟩
  intro x y f
  obtain ⟨i,j,rfl,rfl,hj⟩ := unpack_fraction f
  rw [cut_app,marked_one _ _ hj,cut_ratio, Arithmetic.mul_one, Arithmetic.one_mul]

theorem liftCut_sum {A B : M.obj} (a : M.mem A (NumberCuts M)) (b : M.mem B (NumberCuts M)) :
    sumCut (liftCut M A) (liftCut M B) (liftCut M (CutAdd M A B)) := by
  intro x y f
  obtain ⟨p,q,rfl,rfl,hq⟩ := unpack_fraction f
  rw [cut_app,marked_sum a b p q hq]
  constructor
  · rintro ⟨i,j,e,he,hi,hj,h⟩
    refine ⟨i.v,j.v,e.v,(i +ₘ j).v,cut_fraction i e he,cut_fraction j e he,
      hi.imp (fun eq => zero_iff.mpr (congrArg N.v eq)) (cut_app _ _ _).mpr,
      hj.imp (fun eq => zero_iff.mpr (congrArg N.v eq)) (cut_app _ _ _).mpr,
      (add_iff i j).mpr rfl,(cut_ratio p q (i +ₘ j) e).mpr h⟩
  · rintro ⟨u,v,d,w,fu,fv,hu,hv,t,hw⟩
    obtain ⟨i,e,rfl,rfl,he⟩ := unpack_fraction fu
    let j : N M := ⟨v,nat_iff.mp fv.1⟩
    rw [(add_iff i j).mp t] at hw
    exact ⟨i,j,e,he,hu.imp (fun eq => N.ext (zero_iff.mp eq)) (cut_app A i e).mp,
      hv.imp (fun eq => N.ext (zero_iff.mp eq)) (cut_app B j e).mp,
      (cut_ratio p q (i +ₘ j) e).mp hw⟩

def liftBank (M : Model.{u}) (G : M.obj) :=
  InternalGraph M M.omega (fun j => liftCut M (SumTo M G (asN M j)))

theorem liftBank_graph (G : M.obj) :
    GraphOn M M.omega (liftBank M G) (fun j => liftCut M (SumTo M G (asN M j))) :=
  internal_graph_spec (vLiftCut (vSumTo (V.const G) (Num.norm (V.root M))))

theorem liftBank_maps (G : M.obj) :
    Maps M M.omega (M.power (ProdObj M M.omega M.omega)) (liftBank M G) :=
  maps_of_graph (liftBank_graph G) (fun _ _ => liftCut_bound _)

theorem liftBank_app (G : M.obj) (i : N M) (p : M.obj) :
    app (liftBank M G) i.v p ↔ p = liftCut M (SumTo M G i) := by
  rw [app_read (liftBank_maps G), and_iff_right i.ok, at_read (liftBank_graph G) i.ok,asN_v]

theorem liftCut_series {G F μ : M.obj}
    (g : Maps M M.omega (NumberCuts M) G)
    (b : M.sub (CountableCutSum M G) (CutOne M))
    (ev : ∀ n : N M, ∃ A, app F n.v A ∧ app μ A (liftCut M (IU823FO.read M G n.v))) :
    ∃ S, partialSums μ F S ∧ ∀ x y, fraction x y →
      (app (liftCut M (CountableCutSum M G)) x y ↔ ∃ i p, nat i ∧ app S i p ∧ app p x y) := by
  refine ⟨liftBank M G,⟨⟨_,_,native_omega M,graph_iff.mpr (liftBank_maps G)⟩,?_,?_,?_⟩,?_⟩
  · intro i p hi hp
    let n : N M := ⟨i,nat_iff.mp hi⟩
    rw [(liftBank_app G n p).mp hp]
    exact liftCut_unit (sumTo_mem g n)
      (fun t ht => b t ((countableCutSum_has G t).mpr ⟨n,ht⟩))
  · refine ⟨(0 : N M).v,zero_iff.mpr rfl,(liftBank_app G 0 _).mpr ?_⟩
    rw [sumTo_zero g,liftCut_empty]
    rfl
  · intro i j hi hj
    let n : N M := ⟨i,nat_iff.mp hi⟩
    obtain ⟨A,hA,e⟩ := ev n
    rw [succ_iff] at hj
    subst j
    refine ⟨A,_,_,_,hA,e,(liftBank_app G n _).mpr rfl,(liftBank_app G (S n) _).mpr rfl,?_⟩
    rw [sumTo_succ g]
    exact liftCut_sum (sumTo_mem g n) (g.2 _ n.ok)
  · intro x y f
    obtain ⟨u,v,rfl,rfl,_⟩ := unpack_fraction f
    rw [cut_app,marked_series g]
    constructor
    · rintro ⟨i,h⟩
      exact ⟨i.v,_,nat_iff.mpr i.ok,(liftBank_app G i _).mpr rfl,(cut_app _ _ _).mpr h⟩
    · rintro ⟨i,p,hi,hp,h⟩
      let n : N M := ⟨i,nat_iff.mp hi⟩
      rw [(liftBank_app G n p).mp hp] at h
      exact ⟨n,(cut_app _ _ _).mp h⟩

end IU862.Native.Bridge
end
