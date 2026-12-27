import IU862PowerShift
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

open IU822Internal IU822Internal.DiagProb
local infixl:70 " *ₘ " => times
local infixl:65 " +ₘ " => plus


/-- Restrict the ordered-pair presentation to strictly positive native
rational codes. Membership at numerator zero is recovered by roundedness. -/
def descendCut (M : Model.{u}) (v : M.obj) :=
  collect M (fun x => M.mem x (PositiveQ M) ∧
    M.mem (M.ordered (qRead M x).num.v (qRead M x).den.v) v)

theorem descendCut_spec (v x : M.obj) : M.mem x (descendCut M v) ↔
    M.mem x (PositiveQ M) ∧ M.mem (M.ordered (qRead M x).num.v (qRead M x).den.v) v :=
  collect_spec _ (sep _ (((numQReadNum (V.root M)).v.ord
    (numQReadDen (V.root M)).v).mem (V.const v))) _

theorem vDescendCut {Γ : Type u} {A : Ctx M Γ} {v : Γ → M.obj}
    (d : V A v) : V A (fun a => descendCut M (v a)) := by
  apply V.spec (r := fun a t => ∀ x, M.mem x t ↔ M.mem x (PositiveQ M) ∧
    M.mem (M.ordered (qRead M x).num.v (qRead M x).den.v) (v a))
  · apply D.all
    have x := V.last A.up
    exact (x.mem (V.last A).up).iff ((x.mem (V.const _)).and
      (((numQReadNum x).v.ord (numQReadDen x).v).mem d.up.up))
  · exact fun a t => ⟨fun e => M.ext _ _ fun x => (e x).trans (descendCut_spec _ _).symm,
      fun e => e.symm ▸ descendCut_spec (v a)⟩

theorem descendCut_has (v : M.obj) (q : QPos M) :
    cutHas (descendCut M v) q ↔ app v q.num.v q.den.v := by
  rw [cutHas,descendCut_spec,qRead_code,and_iff_right (qCode_mem q),app_iff]

theorem unitCut_witness {v : M.obj} (h : unitCut v) (x y : N M) (hy : 0 < y) :
    app v x.v y.v ↔ ∃ q : QPos M, cutHas (descendCut M v) q ∧ x *ₘ q.den < q.num *ₘ y := by
  rw [h.2 _ _ (cut_fraction _ _ hy)]
  constructor
  · rintro ⟨a,b,f,t,l⟩
    obtain ⟨i,j,rfl,rfl,hj⟩ := unpack_fraction f
    have r := (cut_ratio x y i j).mp l
    have hi : 0 < i := by
      rcases zle i with e|u
      · subst i
        rw [zero_mul] at r
        exact (lt0 _ r).elim
      · exact u
    let q : QPos M := ⟨i,j,hi,hj⟩
    exact ⟨q,(descendCut_has v q).mpr t,r⟩
  · rintro ⟨q,t,l⟩
    exact ⟨_,_,cut_fraction q.num _ q.den_pos,(descendCut_has v q).mp t,
      (cut_ratio x y q.num q.den).mpr l⟩

theorem descendCut_typed {v : M.obj} (h : unitCut v) : M.mem (descendCut M v) (NumberCuts M) := by
  apply (numerical_cut_spec _).mpr
  refine ⟨fun _ hx => ((descendCut_spec _ _).mp hx).1,?_,?_⟩
  · intro a b ha hb l
    have hq := (descendCut_spec _ _).mp hb
    let x := qRead M a
    let y := qRead M b
    have H : cutHas (descendCut M v) y := by rwa [cutHas,show qCode y = b from qCode_read hq.1]
    have c : cutHas (descendCut M v) x :=
      (descendCut_has v x).mpr ((h.2 _ _ (cut_fraction x.num x.den x.den_pos)).mpr
        ⟨_,_,cut_fraction y.num y.den y.den_pos,(descendCut_has v y).mp H,
          (cut_ratio x.num x.den y.num y.den).mpr ((fractionOrder_cmp_read ha hq.1).mp l)⟩)
    rwa [cutHas,show qCode x = a from qCode_read ha] at c
  · intro a ha
    have c := (descendCut_spec _ _).mp ha
    obtain ⟨q,t,l⟩ := (unitCut_witness h (qRead M a).num _ (qRead M a).den_pos).mp
      (app_iff.mpr c.2)
    refine ⟨qCode q,t,(fractionOrder_cmp_read c.1 (qCode_mem q)).mpr ?_⟩
    rw [qRead_code]
    exact l

theorem liftCut_typed_pair {A p : M.obj} (a : M.mem A (NumberCuts M))
    (h : M.mem p (liftCut M A)) : ∃ x y, orderedPair p x y ∧ fraction x y := by
  obtain ⟨x,y,hx,hy,rfl⟩ := (prodObj_spec _ _ _).mp ((liftCut_spec _ _).mp h).1
  let i : N M := ⟨x,hx⟩
  let j : N M := ⟨y,hy⟩
  exact ⟨_,_,ordered_iff.mpr rfl,cut_fraction i j ((marked_iff a i j).mp h).1⟩

theorem unitCut_lift_ext {v A : M.obj} (h : unitCut v) (a : M.mem A (NumberCuts M))
    (e : ∀ x y, fraction x y → (app v x y ↔ app (liftCut M A) x y)) :
    v = liftCut M A := by
  apply M.ext
  intro p
  constructor
  · intro hp
    obtain ⟨x,y,o,f,_⟩ := h.1 p hp
    rw [ordered_iff.mp o] at hp ⊢
    exact app_iff.mp ((e x y f).mp (app_iff.mpr hp))
  · intro hp
    obtain ⟨x,y,o,f⟩ := liftCut_typed_pair a hp
    rw [ordered_iff.mp o] at hp ⊢
    exact app_iff.mp ((e x y f).mpr (app_iff.mpr hp))

theorem lift_descendCut {v : M.obj} (h : unitCut v) : liftCut M (descendCut M v) = v := by
  symm
  apply unitCut_lift_ext h (descendCut_typed h)
  intro x y f
  obtain ⟨i,j,rfl,rfl,hj⟩ := unpack_fraction f
  rw [cut_app,marked_iff (descendCut_typed h),and_iff_right hj]
  exact unitCut_witness h _ _ hj

theorem lift_one_unique {v : M.obj} (h : rationalValue v (1 : N M).v (1 : N M).v) :
    v = liftCut M (CutOne M) :=
  unitCut_lift_ext h.1 (cutOne_mem M) (fun _ _ f =>
    (h.2.2 _ _ f).trans ((liftCut_one M).2.2 _ _ f).symm)

theorem lift_add_unique {v A B : M.obj} (h : unitCut v) (a : M.mem A (NumberCuts M))
    (b : M.mem B (NumberCuts M)) (e : sumCut (liftCut M A) (liftCut M B) v) :
    v = liftCut M (CutAdd M A B) :=
  unitCut_lift_ext h (cutAdd_mem a b) (fun _ _ f =>
    (e _ _ f).trans (liftCut_sum a b _ _ f).symm)

/-- Compare the prescribed internal partial-sums graph to every native
finite sum. The induction predicate is on the model's own omega. -/
theorem descend_partial {μ F U G D C : M.obj}
    (m : graph μ D C) (f : graph F M.omega D) (u : partialSums μ F U)
    (g : Maps M M.omega (NumberCuts M) G)
    (ev : ∀ n : N M, ∃ A, app F n.v A ∧ app μ A (liftCut M (IU823FO.read M G n.v)))
    (i : N M) : IU823FO.read M U i.v = liftCut M (SumTo M G i) := by
  obtain ⟨⟨_,s⟩,un,⟨o,z,b⟩,step⟩ := u
  have d := seq_iff.mp s
  apply IU823FO.D.ind (r := fun i => IU823FO.read M U i.v = liftCut M (SumTo M G i)) _ _ _ i
  · have j := Num.norm (V.root M)
    exact ((V.const U).rd j.v).eq (vLiftCut (vSumTo (V.const G) j))
  · rw [sumTo_zero g,liftCut_empty]
    obtain rfl := zero_iff.mp z
    exact ((app_read d).mp b).2.symm
  · intro n ih
    obtain ⟨A,v,p,q,a,t,x,y,w⟩ := step n.v (S n).v (nat_iff.mpr n.ok) (succ_iff.mpr rfl)
    obtain ⟨B,hB,l⟩ := ev n
    obtain rfl := app_unique f a hB
    have e := ((app_read d).mp x).2.trans ih
    rw [e,app_unique m t l] at w
    rw [sumTo_succ g, ← ((app_read d).mp y).2]
    exact lift_add_unique (un _ _ (nat_iff.mpr (S n).ok) y) (sumTo_mem g n) (g.2 _ n.ok) w

theorem descend_series {μ F U G D C v : M.obj}
    (m : graph μ D C) (f : graph F M.omega D) (u : partialSums μ F U)
    (g : Maps M M.omega (NumberCuts M) G)
    (ev : ∀ n : N M, ∃ A, app F n.v A ∧ app μ A (liftCut M (IU823FO.read M G n.v)))
    (h : unitCut v)
    (lim : ∀ x y, fraction x y →
      (app v x y ↔ ∃ i p, nat i ∧ app U i p ∧ app p x y)) :
    v = liftCut M (CountableCutSum M G) := by
  have e := descend_partial m f u g ev
  obtain ⟨_,s⟩ := u.1
  have d := seq_iff.mp s
  apply unitCut_lift_ext h (countableCutSum_mem g)
  intro x y fr
  obtain ⟨a,b,rfl,rfl,hb⟩ := unpack_fraction fr
  rw [lim _ _ (cut_fraction a b hb),cut_app,marked_series g]
  constructor
  · rintro ⟨i,p,z,t,w⟩
    let n : N M := ⟨i,nat_iff.mp z⟩
    have k := ((app_read d).mp t).2.trans (e n)
    rw [k] at w
    exact ⟨n,(cut_app _ _ _).mp w⟩
  · rintro ⟨n,w⟩
    exact ⟨n.v,_,nat_iff.mpr n.ok,(app_read d).mpr ⟨n.ok,(e n).symm⟩,(cut_app _ _ _).mpr w⟩

theorem descend_disjoint {G F D : M.obj} (f : Maps M M.omega D F)
    (e : ∀ i : N M, IU823FO.read M F i.v = liftSet M (IU823FO.read M G i.v))
    (d : DisjointRoster M G) : disjointSequence F := by
  intro i j hi hj l A B hA hB x h k
  let r : N M := ⟨i,nat_iff.mp hi⟩
  let s : N M := ⟨j,nat_iff.mp hj⟩
  have er := ((app_read f).mp hA).2.trans (e r)
  have es := ((app_read f).mp hB).2.trans (e s)
  rw [mem_iff,er,liftSet_spec] at h
  rw [mem_iff,es,liftSet_spec] at k
  rcases IU823FO.total r s with (z|a)|a
  · exact l (congrArg N.v z)
  · exact d r s a _ ⟨h.2,k.2⟩
  · exact d s r a _ ⟨k.2,h.2⟩

theorem descend_additive {μ ν D C : M.obj} (d : borelFamily D) (m : graph μ D C)
    (unit : ∀ A v, mem A D → app μ A v → unitCut v)
    (sum : countablyAdditive μ D) (n : Maps M (ActualBorel M) (NumberCuts M) ν)
    (ev : ∀ A, M.mem A (ActualBorel M) →
      app μ (liftSet M A) (liftCut M (IU823FO.read M ν A)))
    (G : M.obj) (g : Maps M M.omega (ActualBorel M) G) (j : DisjointRoster M G) :
    IU823FO.read M ν (RosterUnion M G) = CountableCutSum M (Values M ν G) := by
  obtain ⟨F,f,e⟩ := IU882.realize M.omega D _
    (vLiftSet ((V.const G).rd (V.root M))) (fun i hi => (d.2 _).mpr (lift_borel (g.2 _ hi)))
  have eq (i : N M) := e i.v i.ok
  obtain ⟨A,v,U,a,b,u,t⟩ := sum F (seq_iff.mpr f) (descend_disjoint f eq j)
  have h : A = liftSet M (RosterUnion M G) :=
    M.ext _ _ (fun x => (a x).trans ((lift_union f eq) x).symm)
  subst A
  have hG := (actualBorel_sigma M).2.2.2 G g
  have hv := app_unique m b (ev _ hG)
  have p : Maps M M.omega (NumberCuts M) (Values M ν G) :=
    maps_of_graph (internal_graph_spec ((V.const ν).rd ((V.const G).rd (V.root M))))
      (fun _ hx => n.2 _ (g.2 _ hx))
  have links : ∀ i : N M, ∃ B, app F i.v B ∧
      app μ B (liftCut M (IU823FO.read M (Values M ν G) i.v)) := by
    intro i
    rw [values_read]
    exact ⟨_,(app_read f).mpr ⟨i.ok,(eq i).symm⟩,ev _ (g.2 _ i.ok)⟩
  apply liftCut_inj (n.2 _ hG) (countableCutSum_mem p)
  rw [←hv]
  exact descend_series m (graph_iff.mpr f) u p links (unit _ _ (app_typed m b).1 b) t

/-- Every graph-tape probability on the internal least Borel family is
exactly the lift of a native probability, including its values at empty
and full events and at arbitrary internally coded disjoint unions. -/
theorem descend_probability {μ : M.obj} (p : borelProbability μ) :
    ∃ ν, BorelProbability M ν ∧ lawLift M (translatedFamily M) ν = μ := by
  obtain ⟨D,Y,d,m,unit,norm,sum⟩ := p
  have dom : D = translatedFamily M := M.ext _ _ (fun x =>
    (d.2 x).trans (((translated_borel M).2 x).symm))
  subst D
  have r := graph_iff.mp m
  have val (A : M.obj) (h : M.mem A (ActualBorel M)) :
      unitCut (IU823FO.read M μ (liftSet M A)) :=
    unit _ _ (translated_lift h) ((app_read r).mpr ⟨translated_lift h,rfl⟩)
  obtain ⟨ν,n,e⟩ := IU882.realize (ActualBorel M) (NumberCuts M) _
    (vDescendCut ((V.const μ).rd (vLiftSet (V.root M))))
    (fun A h => descendCut_typed (val A h))
  have ev (A : M.obj) (h : M.mem A (ActualBorel M)) :
      app μ (liftSet M A) (liftCut M (IU823FO.read M ν A)) := by
    apply (app_read r).mpr
    refine ⟨translated_lift h,?_⟩
    rw [e _ h,lift_descendCut (val A h)]
  obtain ⟨X,v,o,t,x,b,z,s,c,a⟩ := norm
  obtain rfl := zero_iff.mp z
  obtain rfl := succ_iff.mp s
  have Xeq : X = liftSet M (C M) := by
    apply M.ext
    intro y
    have q : M.mem (decode M y).v (C M) := (M.power_spec _ _).mpr (decode M y).sub
    rw [liftSet_spec,and_iff_left q]
    exact x y
  have emp : liftSet M M.empty = M.empty := by
    apply M.ext
    intro z
    rw [liftSet_spec]
    exact iff_of_false (fun h => M.empty_spec _ h.2) (M.empty_spec _)
  refine ⟨ν,⟨n,?_,?_,descend_additive d m unit sum n ev⟩,?_⟩
  · have h := ev _ (borel_empty M)
    rw [emp] at h
    exact (liftCut_zero_iff (n.2 _ (borel_empty M))).mp (app_unique m h a)
  · have h := (actualBorel_sigma M).2.1
    rw [Xeq] at b
    exact liftCut_inj (n.2 _ h) (cutOne_mem M)
      ((app_unique m (ev _ h) b).trans (lift_one_unique c))
  · apply graphOn_eq (lawLift_graph _ _) r.1
    intro A h
    obtain ⟨u,t⟩ := (translated_spec _).mp h
    have w := ev _ t
    rw [liftSet_pull u] at w
    exact ((app_read r).mp w).2

theorem native_fair_exists (ad : AD M) : ∃ μ, NativeFair M μ := by
  let _ : Nonempty M.obj := ⟨M.empty⟩
  obtain ⟨μ,h⟩ := zf_ad_fairCoin_exists (native_zf M) (native_internal_ad ad)
  obtain ⟨ν,p,e⟩ := descend_probability h.1
  exact ⟨ν,p,by rw [e]; exact h⟩

end IU862.Native.Bridge
end
