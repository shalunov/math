import IU4101DictionaryInitial

open IU16410 IU823FO IU4101ADRecoding IU4101DictionaryInitial
open IU4101FiniteBasis IU4101SignedBasis IU4102.Native Classical
noncomputable section
namespace IU4101RawInitial
universe u
variable {M K : Model.{u}}
set_option maxHeartbeats 9000000
set_option maxRecDepth 8500

local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

variable (J : Inclusion M K)

theorem bits_abs (x : M.obj) : IU4102.Native.Bits (J.i x) ↔ IU4102.Native.Bits x := by
  constructor
  · rintro (e|⟨z,o,s⟩)
    · exact .inl ((J.initial.voidAbs _).mp e)
    · obtain ⟨y,h,r⟩ := J.initial.succBack s
      subst z
      exact .inr ⟨y,(J.initial.voidAbs _).mp o,h⟩
  · rintro (e|⟨z,o,s⟩)
    · exact .inl ((J.initial.voidAbs _).mpr e)
    · exact .inr ⟨J.i z,(J.initial.voidAbs _).mpr o,(J.initial.succAbs _ _).mpr s⟩

private theorem graph_carrier_up {A f : M.obj} {P : M.obj → Prop} {Q : K.obj → Prop}
    (g : IU4102.graph f (IU4102.el A) P) (up : ∀ x, P x → Q (J.i x)) :
    IU4102.graph (J.i f) (IU4102.el (J.i A)) Q :=
  J.initial.graphUp g (fun x => (J.initial.mem x A).mpr) up
    (fun y => (J.initial.down A y).mp)

theorem raw_address_up {a D : M.obj} (raw : RawAddressData M.omega a D) :
    RawAddressData K.omega (J.i a) (J.i D) := by
  rw [←J.omega]
  refine ⟨graph_carrier_up J raw.family (fun _ _ => trivial),?_,?_,?_⟩
  · intro x y vv z
    obtain ⟨i,f,v,e,d⟩ := J.initial.back vv
    subst x y
    exact graph_carrier_up J (raw.base i _ v ((J.initial.voidAbs _).mp z))
      (fun _ g => graph_carrier_up J g (fun x => (bits_abs J x).mpr))
  · intro x j y vv s
    obtain ⟨i,g,v,e,d⟩ := J.initial.back vv
    subst x y
    obtain ⟨b,t,rfl⟩ := J.initial.succBack s
    exact graph_carrier_up J (raw.successor i b g v t) (fun _ => J.initial.subUp)
  · intro x y vv l
    obtain ⟨i,g,v,e,d⟩ := J.initial.back vv
    subst x y
    exact graph_carrier_up J (raw.limit i g v ((J.initial.limAbs _).mp l))
      (fun _ g => graph_carrier_up J g (fun x => (J.initial.mem x _).mpr))

theorem raw_test_abs (D i k n m : M.obj) :
    RawTest (J.i D) (J.i i) (J.i k) (J.i n) (J.i m) ↔ RawTest D i k n m := by
  have hasSucc : (∃ j, IU4102.succ j (J.i i)) ↔ (∃ j, IU4102.succ j i) := by
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨y,t,_⟩ := J.initial.succBack h
      exact ⟨y,t⟩
    · rintro ⟨y,h⟩
      exact ⟨J.i y,(J.initial.succAbs _ _).mpr h⟩
  have test (x : M.obj) :
      (((IU4102.void (J.i i) ∨ IU4102.lim (J.i i)) ∧ IU4102.val (J.i x) (J.i n) (J.i m)) ∨
        ((∃ j, IU4102.succ j (J.i i)) ∧ J.i n ∈ J.i x)) ↔
      (((IU4102.void i ∨ IU4102.lim i) ∧ IU4102.val x n m) ∨ ((∃ j, IU4102.succ j i) ∧ n ∈ x)) :=
    or_congr (and_congr (or_congr (J.initial.voidAbs _) (J.initial.limAbs _)) (J.initial.valAbs _ _ _))
      (and_congr hasSucc (J.initial.mem _ _))
  constructor
  · rintro ⟨F',d,e,f,v⟩
    obtain ⟨F,h,rfl⟩ := J.initial.value e
    obtain ⟨d,t,rfl⟩ := J.initial.value f
    exact ⟨F,d,h,t,(test d).mp v⟩
  · rintro ⟨F,d,h,t,v⟩
    exact ⟨J.i F,J.i d,J.initial.valUp h,J.initial.valUp t,(test d).mpr v⟩

theorem coordinate_read_abs {I S z u v t j : M.obj} {a b c d : K.obj} :
    CoordinateRead (J.i I) (J.i S) (J.i z) (J.i u) (J.i v) (J.i t) (J.i j) a b c d ↔
      ∃ a' b' c' d', CoordinateRead I S z u v t j a' b' c' d' ∧
        J.i a' = a ∧ J.i b' = b ∧ J.i c' = c ∧ J.i d' = d := by
  constructor
  · rintro ⟨q,h,k,s,hs,hz,ik,hb,hc,hd⟩
    obtain ⟨h',q',ss,rfl,rfl⟩ := J.initial.back hs
    obtain ⟨l,hz',rfl⟩ := J.initial.value hz
    obtain ⟨a',l',it,e,w⟩ := J.initial.back ik
    have r := J.initial.one _ _ w
    subst l'
    obtain ⟨b',bval,f⟩ := J.initial.value hb
    obtain ⟨c',cval,g⟩ := J.initial.value hc
    obtain ⟨d',dval,m⟩ := J.initial.value hd
    exact ⟨a',b',c',d',⟨q',h',l,(J.initial.succAbs _ _).mp s,ss,hz',it,bval,cval,dval⟩,e,f,g,m⟩
  · rintro ⟨a',b',c',d',⟨q,h,k,s,hs,hz,ik,hb,hc,hd⟩,rfl,rfl,rfl,rfl⟩
    exact ⟨J.i q,J.i h,J.i k,(J.initial.succAbs _ _).mpr s,
      J.initial.valUp hs,J.initial.valUp hz,J.initial.valUp ik,
      J.initial.valUp hb,J.initial.valUp hc,J.initial.valUp hd⟩

theorem coordinate_plan_down {a I S z u v t : M.obj}
    (plan : CoordinatePlan K.omega (J.i a) (J.i I) (J.i S) (J.i z) (J.i u) (J.i v) (J.i t)) :
    CoordinatePlan M.omega a I S z u v t := by
  refine ⟨⟨(J.initial.mem _ _).mp (J.omega.symm ▸ plan.root.1),
    (J.initial.voidAbs _).mp plan.root.2⟩,?_,?_⟩
  · intro j i k n m i' k' n' m' c c'
    have t0 := (coordinate_read_abs J).mpr ⟨i,k,n,m,c,rfl,rfl,rfl,rfl⟩
    have t1 := (coordinate_read_abs J).mpr ⟨i',k',n',m',c',rfl,rfl,rfl,rfl⟩
    obtain ⟨e,f,g,h⟩ := plan.unique _ _ _ _ _ _ _ _ _ t0 t1
    exact ⟨J.initial.one _ _ e,J.initial.one _ _ f,J.initial.one _ _ g,J.initial.one _ _ h⟩
  · intro i k n m ia kw nw mw
    have a0 : J.i i ∈ J.i a := (J.initial.mem _ _).mpr ia
    have up (x : M.obj) (h : x ∈ M.omega) : J.i x ∈ K.omega :=
      J.omega ▸ (J.initial.mem _ _).mpr h
    obtain ⟨j,jw,h⟩ := plan.onto _ _ _ _ a0 (up k kw) (up n nw) (up m mw)
    obtain ⟨j',hj,rfl⟩ := (J.initial.down M.omega j).mp (J.omega.symm ▸ jw)
    obtain ⟨i',k',n',m',c,e,f,g,h⟩ := (coordinate_read_abs J).mp h
    have ie := J.initial.one _ _ e
    have ke := J.initial.one _ _ f
    have ne := J.initial.one _ _ g
    have me := J.initial.one _ _ h
    subst i' k' n' m'
    exact ⟨j',hj,c⟩

open IU4103 IU4103.Form in
/-- Build an actual internal raw basis from a fixed inherited
    coordinate plan. The smaller universe need not satisfy AD. -/
theorem raw_bank_of_plan (H : IU4102.ZF M.obj) (hw : IU4102.omega M.omega)
    {a X I S z u v t : M.obj}
    (dX : ∀ x, M.mem x X ↔ RawAddressData M.omega a x)
    (plan : CoordinatePlan M.omega a I S z u v t) :
    ∃ B, IU4101.Basic M.omega X B ∧
      ∀ j U, IU4102.val B j U ↔ M.mem j M.omega ∧ IndexedRawCylinder X I S z u v t j U := by
  obtain ⟨B,b,e⟩ := makeGraph (A := IU4102.el M.omega) (B := fun U => IU4102.sub U X) H
    ⟨M.omega,fun _ => Iff.rfl⟩ (IndexedRawCylinder X I S z u v t)
    (ex (both (pairF 1 2 0) (indexedRawCylinderF 3 4 5 6 7 8 9 2 0)))
    (IU4102.push X (IU4102.push I (IU4102.push S (IU4102.push z (IU4102.push u (IU4102.push v fun _ => t))))))
    (by intros; simp only [exS,andS,pairS,indexedRawCylinderS,IU4102.push])
    (by
      rintro j U _ (⟨_,_,_,_,_,r⟩|⟨_,r⟩) D h
      · exact ((r D).mp h).1
      · exact r ▸ h)
    (fun j _ => indexedRawCylinderExists H plan j)
  refine ⟨B,⟨b,?_,?_⟩,e⟩
  · intro D dm
    have blank : ¬ ∃ i k n m, CoordinateRead I S z u v t z i k n m := by
      rintro ⟨_,_,_,_,q,_,_,s,_,_,_,_,_,_⟩
      exact plan.root.2 q ((s q).mpr (.inr rfl))
    exact ⟨z,plan.root.1,X,(e z X).mpr ⟨plan.root.1,.inr ⟨blank,rfl⟩⟩,dm⟩
  · intro D U d u h
    apply rawCoordinatesSeparate H hw ((dX D).mp d) ((dX U).mp u)
    intro i k n m ia kw nw mw
    obtain ⟨j,jw,co⟩ := plan.onto i k n m ia kw nw mw
    obtain ⟨s,fs⟩ := rawCylinderExists H X i k n m
    have rr := (fs s).mpr rfl
    have js := (e j s).mpr ⟨jw,.inl ⟨i,k,n,m,co,rr⟩⟩
    have test (x : M.obj) (xX : M.mem x X) : IU4102.row B j x ↔ RawTest x i k n m := by
      refine ⟨?_,fun t => ⟨s,js,(rr x).mpr ⟨xX,t⟩⟩⟩
      rintro ⟨s',h',x'⟩
      exact ((rr x).mp (IU4103.unique b h' js ▸ x')).2
    exact (test D d).symm.trans ((h j jw).trans (test U u))

def indexedTruth {P : Model.{u}} (I S z u v t j x : P.obj) :=
  (∃ i k n m, CoordinateRead I S z u v t j i k n m ∧ RawTest x i k n m) ∨
   ¬ ∃ i k n m, CoordinateRead I S z u v t j i k n m

theorem indexed_truth_abs (I S z u v t j x : M.obj) :
    indexedTruth (J.i I) (J.i S) (J.i z) (J.i u) (J.i v) (J.i t) (J.i j) (J.i x) ↔
      indexedTruth I S z u v t j x := by
  unfold indexedTruth
  refine or_congr ⟨?_,?_⟩ (not_congr ⟨?_,?_⟩)
  · rintro ⟨a,b,c,d,h,test⟩
    obtain ⟨a',b',c',d',co,rfl,rfl,rfl,rfl⟩ := (coordinate_read_abs J).mp h
    exact ⟨a',b',c',d',co,(raw_test_abs J _ _ _ _ _).mp test⟩
  · rintro ⟨a,b,c,d,co,test⟩
    exact ⟨J.i a,J.i b,J.i c,J.i d,(coordinate_read_abs J).mpr ⟨a,b,c,d,co,rfl,rfl,rfl,rfl⟩,
      (raw_test_abs J _ _ _ _ _).mpr test⟩
  · rintro ⟨a,b,c,d,h⟩
    obtain ⟨a',b',c',d',co,_,_,_,_⟩ := (coordinate_read_abs J).mp h
    exact ⟨a',b',c',d',co⟩
  · rintro ⟨a,b,c,d,co⟩
    exact ⟨J.i a,J.i b,J.i c,J.i d,(coordinate_read_abs J).mpr ⟨a,b,c,d,co,rfl,rfl,rfl,rfl⟩⟩

theorem indexed_truth_of_rows {P : Model.{u}} (H : IU4102.ZF P.obj)
    {X O I S z u v t j x : P.obj}
    (r : ∀ j U, IU4102.val O j U ↔ P.mem j P.omega ∧ IndexedRawCylinder X I S z u v t j U)
    (hj : P.mem j P.omega) (hx : P.mem x X) :
    IU4102.row O j x ↔ indexedTruth I S z u v t j x := by
  constructor
  · rintro ⟨s,v,hs⟩
    rcases ((r _ _).mp v).2 with ⟨i,k,n,m,c,h⟩|⟨bl,e⟩
    · exact .inl ⟨i,k,n,m,c,((h x).mp hs).2⟩
    · exact .inr bl
  · rintro (⟨i,k,n,m,c,h⟩|bl)
    · obtain ⟨V,f⟩ := rawCylinderExists H X i k n m
      have raw := (f V).mpr rfl
      exact ⟨V,(r _ _).mpr ⟨hj,.inl ⟨i,k,n,m,c,raw⟩⟩,(raw x).mpr ⟨hx,h⟩⟩
    · exact ⟨X,(r _ _).mpr ⟨hj,.inr ⟨bl,rfl⟩⟩,hx⟩

theorem signed_abs {O x : M.obj} {O' : K.obj}
    (h : ∀ j : N M, IU4102.row O' (J.number j).v (J.i x) ↔ IU4102.row O j.v x) (j : N M) :
    signed O' (J.i x) (J.number j) ↔ signed O x j := by
  have z : hi (J.number j) = 0 ↔ hi j = 0 := by
    rw [←J.hi_abs,←J.number_zero]
    exact ⟨J.number_inj,congrArg J.number⟩
  unfold signed
  rw [←J.lo_abs]
  by_cases b : hi j = 0
  · rw [ite_eq_left b,ite_eq_left (z.mpr b)]
    exact h _
  · rw [ite_eq_right b,ite_eq_right (fun c => b (z.mp c))]
    exact not_congr (h _)

theorem finite_rows_abs {O x : M.obj} {O' : K.obj}
    (h : ∀ j : N M, IU4102.row O' (J.number j).v (J.i x) ↔ IU4102.row O j.v x) (w : N M) :
    AllTests O' (J.i x) (J.number w) ↔ AllTests O x w := by
  have zero (t : N M) : J.number t ≠ 0 ↔ t ≠ 0 := by
    rw [←J.number_zero]
    exact not_congr ⟨J.number_inj,congrArg J.number⟩
  unfold AllTests Test
  rw [←J.lo_abs]
  constructor
  · intro a n nn q
    have b := a (J.number n) ((J.number_lt _ _).mpr nn)
    rw [←J.look_abs,←J.pred_abs] at b
    exact (h _).mp (b ((zero _).mpr q))
  · intro a n nn q
    obtain ⟨k,rfl⟩ := J.number_surj n
    rw [←J.look_abs] at q ⊢
    rw [←J.pred_abs]
    exact (h _).mpr (a k ((J.number_lt _ _).mp nn) ((zero _).mp q))

/-- The original physical source and its exact already fixed outer
    signed finite basis have a genuine small-model source and basis.
    No AD is assumed of the smaller model, and its raw product is
    not identified with the full outer product. -/
theorem fixed_source_basis (J : Inclusion M K)
    (HM : IU4102.ZF M.obj) (HK : IU4102.ZF K.obj) (hw : IU4102.omega M.omega)
    (P : IU4101PhysicalTopology.RawPlan K) {a I S z u v t : M.obj}
    (ea : J.i a = P.a) (ei : J.i I = P.J) (es : J.i S = P.S)
    (ez : J.i z = P.z) (eu : J.i u = P.u) (ev : J.i v = P.v) (et : J.i t = P.t)
    {A B : K.obj} (outer : IU4101PhysicalTopology.Refined P A B) :
    ∃ X B₀, (∀ x, M.mem x X ↔ RawAddressData M.omega a x) ∧
      IU4101.Basic M.omega X B₀ ∧
      (∀ x, M.mem x X → K.mem (J.i x) P.X) ∧
      ∀ x, M.mem x X → ∀ j : N M,
        IU4102.row B (J.number j).v (J.i x) ↔ IU4102.row B₀ j.v x := by
  have plan : CoordinatePlan K.omega (J.i a) (J.i I) (J.i S) (J.i z) (J.i u) (J.i v) (J.i t) := by
    rw [ea,ei,es,ez,eu,ev,et]
    exact P.places
  have out : ∀ j U, IU4102.val P.O j U ↔ K.mem j K.omega ∧
      IndexedRawCylinder P.X (J.i I) (J.i S) (J.i z) (J.i u) (J.i v) (J.i t) j U := by
    intro j U
    rw [ei,es,ez,eu,ev,et]
    exact P.old_rows j U
  obtain ⟨X,hX⟩ := rawAddressProduct HM hw (a:=a)
  have h (x : M.obj) : M.mem x X ↔ RawAddressData M.omega a x := hX x
  have lift (x : M.obj) (hx : M.mem x X) : K.mem (J.i x) P.X :=
    (P.raw _).mpr (ea ▸ raw_address_up J ((h x).mp hx))
  obtain ⟨O,old,rows⟩ := raw_bank_of_plan HM hw h (coordinate_plan_down J plan)
  obtain ⟨A₀,B₀,_,basic,sing,fin,_,_⟩ := actual_signed_finite_basis old
  refine ⟨X,B₀,h,basic,lift,fun x hx w => ?_⟩
  have o (j : N M) : IU4102.row P.O (J.number j).v (J.i x) ↔ IU4102.row O j.v x := by
    exact (indexed_truth_of_rows HK out (J.number j).ok (lift x hx)).trans
      ((indexed_truth_abs J _ _ _ _ _ _ _ _).trans (indexed_truth_of_rows HM rows j.ok hx).symm)
  have s (j : N M) : IU4102.row A (J.number j).v (J.i x) ↔ IU4102.row A₀ j.v x := by
    rw [outer.signed_rows,sing,and_iff_right (lift x hx),and_iff_right hx]
    exact signed_abs J o j
  rw [outer.rows,fin,and_iff_right (lift x hx),and_iff_right hx]
  exact finite_rows_abs J s w

end IU4101RawInitial
