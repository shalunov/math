import IU862NativeRationalInterpolation

/-! The concrete physical cut operation graphs satisfy the exact
scalar structures consumed by the projective product and premeasure. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5200000
set_option maxRecDepth 6200

theorem cutAdd_comm {A B : M.obj} (a : M.mem A (NumberCuts M)) (b : M.mem B (NumberCuts M)) :
    CutAdd M A B = CutAdd M B A := cut_op_comm false a b

theorem cutMul_comm {A B : M.obj} (a : M.mem A (NumberCuts M)) (b : M.mem B (NumberCuts M)) :
    CutMul M A B = CutMul M B A := cut_op_comm true a b

theorem cut_add_assoc_sub {A B C : M.obj} (a : M.mem A (NumberCuts M))
    (b : M.mem B (NumberCuts M)) (c : M.mem C (NumberCuts M)) :
    M.sub (CutAdd M (CutAdd M A B) C) (CutAdd M A (CutAdd M B C)) := by
  have ab := cutAdd_mem a b
  have bc := cutAdd_mem b c
  intro x hx
  have e := qCode_read (((numerical_cut_spec _).mp (cutAdd_mem ab c)).1 _ hx)
  let q := qRead M x
  have z : cutHas (CutAdd M (CutAdd M A B) C) q := by rwa [cutHas,e]
  have h : cutHas (CutAdd M A (CutAdd M B C)) q := by
    apply (cutAdd_has a bc _).mpr
    rcases (cutAdd_has ab c _).mp z with h|h|⟨t,u,ht,hu,l⟩
    · rcases (cutAdd_has a b _).mp h with h|h|⟨y,w,hy,hw,l⟩
      · exact .inl h
      · exact .inr (.inl ((cutAdd_has b c _).mpr (.inl h)))
      · exact .inr (.inr ⟨y,w,hy,(cutAdd_has b c _).mpr (.inl hw),l⟩)
    · exact .inr (.inl ((cutAdd_has b c _).mpr (.inr (.inl h))))
    · rcases (cutAdd_has a b _).mp ht with h|h|⟨y,w,hy,hw,lt⟩
      · exact .inr (.inr ⟨t,u,h,(cutAdd_has b c _).mpr (.inr (.inl hu)),l⟩)
      · exact .inr (.inl ((cutAdd_has b c _).mpr (.inr (.inr ⟨t,u,h,hu,l⟩))))
      · have p := (qEq_lt_right (q_add_assoc y w u)).mp (qLt_trans l ((q_add_lt_right u).mpr lt))
        rcases q_add_right_rounded p with small|⟨r,rr,tail⟩
        · exact .inl (numerical_cut_down a hy small)
        · exact .inr (.inr ⟨y,r,hy,(cutAdd_has b c _).mpr (.inr (.inr ⟨w,u,hw,hu,rr⟩)),tail⟩)
  rwa [cutHas,e] at h

theorem cut_add_assoc {A B C : M.obj} (a : M.mem A (NumberCuts M))
    (b : M.mem B (NumberCuts M)) (c : M.mem C (NumberCuts M)) :
    CutAdd M (CutAdd M A B) C = CutAdd M A (CutAdd M B C) := by
  have d := cut_add_assoc_sub c b a
  rw [cutAdd_comm c b,cutAdd_comm (cutAdd_mem b c) a,
    cutAdd_comm b a,cutAdd_comm c (cutAdd_mem a b)] at d
  exact M.ext _ _ fun x => ⟨cut_add_assoc_sub a b c x,d x⟩

theorem cut_mul_assoc_sub {A B C : M.obj} (a : M.mem A (NumberCuts M))
    (b : M.mem B (NumberCuts M)) (c : M.mem C (NumberCuts M)) :
    M.sub (CutMul M (CutMul M A B) C) (CutMul M A (CutMul M B C)) := by
  have ab := cutMul_mem a b
  have bc := cutMul_mem b c
  intro x hx
  have e := qCode_read (((numerical_cut_spec _).mp (cutMul_mem ab c)).1 _ hx)
  let q := qRead M x
  have h : cutHas (CutMul M (CutMul M A B) C) q := by rwa [cutHas,e]
  obtain ⟨s,t,hs,ht,f⟩ := (cutMul_has ab c q).mp h
  obtain ⟨u,v,hu,hv,l⟩ := (cutMul_has a b s).mp hs
  have p := (qEq_lt_right (q_mul_assoc u v t)).mp (qLt_trans f ((q_mul_lt_right t).mpr l))
  obtain ⟨z,qz,qu⟩ := q_mul_right_rounded p
  have zz := (cutMul_has a bc q).mpr ⟨u,z,hu,(cutMul_has b c z).mpr ⟨v,t,hv,ht,qz⟩,qu⟩
  rwa [cutHas,e] at zz

theorem cut_mul_assoc {A B C : M.obj} (a : M.mem A (NumberCuts M))
    (b : M.mem B (NumberCuts M)) (c : M.mem C (NumberCuts M)) :
    CutMul M (CutMul M A B) C = CutMul M A (CutMul M B C) := by
  have d := cut_mul_assoc_sub c b a
  rw [cutMul_comm c b,cutMul_comm (cutMul_mem b c) a,
    cutMul_comm b a,cutMul_comm c (cutMul_mem a b)] at d
  exact M.ext _ _ fun x => ⟨cut_mul_assoc_sub a b c x,d x⟩

theorem cut_common_upper {A : M.obj} (a : M.mem A (NumberCuts M)) {s t : QPos M}
    (sA : cutHas A s) (tA : cutHas A t) : ∃ z, cutHas A z ∧ QLt s z ∧ QLt t z := by
  rcases q_trichotomy s t with h|e|h
  · obtain ⟨v,hv,g⟩ := numerical_cut_round a tA
    exact ⟨v,hv,qLt_trans h g,g⟩
  · obtain ⟨v,hv,g⟩ := numerical_cut_round a tA
    exact ⟨v,hv,(qEq_lt_left e).mpr g,g⟩
  · obtain ⟨v,hv,g⟩ := numerical_cut_round a sA
    exact ⟨v,hv,g,qLt_trans h g⟩

theorem rational_product_sub {B C : M.obj} (b : M.mem B (NumberCuts M)) (c : M.mem C (NumberCuts M))
    {s t : QPos M} (sB : cutHas B s) (tC : cutHas C t) :
    M.sub (RationalCut M (qMul s t)) (CutMul M B C) := by
  intro x hx
  obtain ⟨p,l⟩ := (rationalCut_spec _ _).mp hx
  have y := (cutMul_has b c (qRead M x)).mpr ⟨s,t,sB,tC,l⟩
  rwa [cutHas,qCode_read p] at y

theorem cut_left_distrib {A B C : M.obj} (a : M.mem A (NumberCuts M))
    (b : M.mem B (NumberCuts M)) (c : M.mem C (NumberCuts M)) :
    CutMul M A (CutAdd M B C) = CutAdd M (CutMul M A B) (CutMul M A C) := by
  have bc := cutAdd_mem b c
  have ab := cutMul_mem a b
  have ac := cutMul_mem a c
  apply numerical_cut_ext (cutMul_mem a bc) (cutAdd_mem ab ac)
  intro q
  rw [cutMul_has a bc,cutAdd_has ab ac]
  constructor
  · rintro ⟨s,t,sa,tt,h⟩
    rcases (cutAdd_has b c t).mp tt with tb|tc|⟨u,v,ub,vc,e⟩
    · exact .inl ((cutMul_has a b q).mpr ⟨s,t,sa,tb,h⟩)
    · exact .inr (.inl ((cutMul_has a c q).mpr ⟨s,t,sa,tc,h⟩))
    · have ell := (qEq_lt_right (q_mul_add s u v)).mp (qLt_trans h ((q_mul_lt_left s).mpr e))
      have inR := (rationalCut_has _ _).mpr ell
      rw [← cut_add_rational] at inR
      exact (cutAdd_has ab ac q).mp (cut_add_mono (rationalCut_mem _) (rationalCut_mem _) ab ac
        (rational_product_sub a b sa ub) (rational_product_sub a c sa vc) _ inR)
  · rintro (h|h|⟨u,v,hu,hv,uv⟩)
    · obtain ⟨s,t,hs,ht,l⟩ := (cutMul_has a b q).mp h
      exact ⟨s,t,hs,(cutAdd_has b c t).mpr (.inl ht),l⟩
    · obtain ⟨s,t,hs,ht,l⟩ := (cutMul_has a c q).mp h
      exact ⟨s,t,hs,(cutAdd_has b c t).mpr (.inr (.inl ht)),l⟩
    · obtain ⟨s,t,hs,ht,lr⟩ := (cutMul_has a b u).mp hu
      obtain ⟨x,y,hx,hy,ll⟩ := (cutMul_has a c v).mp hv
      obtain ⟨z,hz,zs,zx⟩ := cut_common_upper a hs hx
      have p := qLt_trans lr ((q_mul_lt_right t).mpr zs)
      have w := qLt_trans ll ((q_mul_lt_right y).mpr zx)
      have ql := (qEq_lt_right (q_mul_add z t y)).mpr
        (qLt_trans uv (qLt_trans ((q_add_lt_right v).mpr p) ((q_add_lt_left (qMul z t)).mpr w)))
      obtain ⟨t',yt,qt⟩ := q_mul_right_rounded ql
      exact ⟨z,t',hz,(cutAdd_has b c _).mpr (.inr (.inr ⟨t,y,ht,hy,yt⟩)),qt⟩

def CutOperator (M : Model.{u}) (prod : Bool) :=
  InternalGraph M (ProdObj M (NumberCuts M) (NumberCuts M)) (fun q =>
    CutOp M prod (First M q) (Second M q))

theorem cutOperator_graph (prod : Bool) :
    GraphOn M (ProdObj M (NumberCuts M) (NumberCuts M)) (CutOperator M prod)
      (fun q => CutOp M prod (First M q) (Second M q)) :=
  internal_graph_spec (vCutOp prod (vFirst (V.root M)) (vSecond (V.root M)))

theorem cutOperator_maps (prod : Bool) :
    Maps M (ProdObj M (NumberCuts M) (NumberCuts M)) (NumberCuts M) (CutOperator M prod) := by
  apply maps_of_graph (cutOperator_graph _)
  intro x hx
  obtain ⟨a,b,ha,hb,rfl⟩ := (prodObj_spec _ _ _).mp hx
  rw [first_ord,second_ord]
  exact cutOp_mem prod ha hb

theorem cutOperator_read {a b : M.obj} (prod : Bool) (ha : M.mem a (NumberCuts M))
    (hb : M.mem b (NumberCuts M)) : Apply2 M (CutOperator M prod) a b = CutOp M prod a b := by
  rw [Apply2,at_read (cutOperator_graph prod) (pair_mem ha hb)]
  simp only [first_ord,second_ord]

theorem numerical_additive (M : Model.{u}) :
    AdditiveMass M (NumberCuts M) M.empty (CutOperator M false) := by
  refine ⟨numerical_zero M,cutOperator_maps false,?_,?_,?_,?_⟩
  · intro x hx
    rw [cutOperator_read false (numerical_zero M) hx,cut_op_comm false (numerical_zero M) hx]
    exact cut_add_zero hx
  · intro x hx
    rw [cutOperator_read false hx (numerical_zero M)]
    exact cut_add_zero hx
  · intro x y z hx hy hz
    rw [cutOperator_read false hx hy,cutOperator_read false hy hz,
      cutOperator_read false (cutAdd_mem hx hy) hz,cutOperator_read false hx (cutAdd_mem hy hz)]
    exact cut_add_assoc hx hy hz
  · intro x y hx hy
    rw [cutOperator_read false hx hy,cutOperator_read false hy hx]
    exact cut_op_comm false hx hy

theorem numerical_product (M : Model.{u}) :
    ScalarProduct M (NumberCuts M) (CutOne M) (CutOperator M false) (CutOperator M true) := by
  refine ⟨cutOne_mem M,cutOperator_maps false,cutOperator_maps true,?_,?_,?_,?_⟩
  · intro x hx
    rw [cutOperator_read true (cutOne_mem M) hx,cut_op_comm true (cutOne_mem M) hx]
    exact cut_mul_one hx
  · intro x hx
    rw [cutOperator_read true hx (cutOne_mem M)]
    exact cut_mul_one hx
  · intro x y z hx hy hz
    rw [cutOperator_read false hy hz,cutOperator_read true hx (cutAdd_mem hy hz),
      cutOperator_read true hx hy,cutOperator_read true hx hz,
      cutOperator_read false (cutMul_mem hx hy) (cutMul_mem hx hz)]
    exact cut_left_distrib hx hy hz
  · intro x y z hx hy hz
    rw [cutOperator_read false hx hy,cutOperator_read true (cutAdd_mem hx hy) hz,
      cutOperator_read true hx hz,cutOperator_read true hy hz,
      cutOperator_read false (cutMul_mem hx hz) (cutMul_mem hy hz)]
    change CutOp M true (CutOp M false x y) z = CutOp M false (CutOp M true x z) (CutOp M true y z)
    rw [cut_op_comm true (cutAdd_mem hx hy) hz,cut_op_comm true hx hz,cut_op_comm true hy hz]
    exact cut_left_distrib hz hx hy

end IU862.Native.Arithmetic
end
