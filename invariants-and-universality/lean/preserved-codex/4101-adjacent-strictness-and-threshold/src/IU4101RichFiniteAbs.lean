import IU4101RichBook
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Rich
open IU16410 IU823FO IU4101ChartLift IU4101Chart IU4101LimitLocation
open IU4101InternalCollapse IU4102.Native IU4103 IU4101ADRecoding IU4101FrozenAncestors
open IU4101DictionaryInitial IU4101ActualRelative IU222FO.ActualRelative IU4101Fusion
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M K : Model.{u}}
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000


theorem numeric_up (J : Inclusion M K) {f x : M.obj}
    (fm : maps f x M.omega) : maps (J.i f) (J.i x) K.omega := by
  rw [← J.omega]
  exact J.initial.graphUp fm (fun a ax => (J.initial.mem a x).mpr ax)
    (fun b bw => (J.initial.mem b M.omega).mpr bw) (fun a h => (J.initial.down x a).mp h)

theorem pair_up (J : Inclusion M K) (x y : M.obj) :
    J.i (M.ordered x y) = K.ordered (J.i x) (J.i y) :=
  (pair_iff _ _ _).mp (J.initial.pairUp ((pair_iff _ _ _).mpr rfl))

theorem decode_up (J : Inclusion M K) (n w : N M) :
    J.i (decodeHistory M n w) = decodeHistory K (J.number n) (J.number w) := by
  apply K.ext
  intro z
  rw [decodeHistory_spec]
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := (J.initial.down _ _).mp h
    obtain ⟨i,lt,rfl⟩ := (decodeHistory_spec M n w u).mp hu
    refine ⟨J.number i,(J.number_lt _ _).mpr lt,?_⟩
    rw [pair_up,← J.look_abs]
    rfl
  · rintro ⟨i,lt,rfl⟩
    obtain ⟨j,rfl⟩ := J.number_surj i
    refine (J.initial.down _ _).mpr ⟨M.ordered j.v (look w j).v,
      (decodeHistory_spec M n w _).mpr ⟨j,(J.number_lt _ _).mp lt,rfl⟩,?_⟩
    rw [pair_up,← J.look_abs]
    rfl

/-- Even at a nonstandard length every outer word belongs to the
initial model. This uses the original numerical history decoder. -/
theorem finite_down (J : Inclusion M K) (n : N M) {u : K.obj}
    (um : maps u (J.i n.v) K.omega) : ∃ t, maps t n.v M.omega ∧ J.i t = u := by
  obtain ⟨w,eq⟩ := J.number_surj (encodeHistory K (J.number n) u)
  refine ⟨decodeHistory M n w,decoded_finite_graph M n w,?_⟩
  rw [decode_up,eq]
  exact history_round_trip (n := J.number n) um

theorem past_up (J : Inclusion M K) {p h t : M.obj}
    (pr : past p h t) : past (J.i p) (J.i h) (J.i t) := by
  intro z
  constructor
  · intro h'
    obtain ⟨u,ut,rfl⟩ := (J.initial.down t z).mp h'
    obtain ⟨up,i,ih,x,px⟩ := (pr u).mp ut
    exact ⟨(J.initial.mem u p).mpr up,J.i i,(J.initial.mem i h).mpr ih,J.i x,J.initial.pairUp px⟩
  · rintro ⟨zp,i,ih,x,px⟩
    obtain ⟨u,up,rfl⟩ := (J.initial.down p z).mp zp
    obtain ⟨j,jh,rfl⟩ := (J.initial.down h i).mp ih
    obtain ⟨y,_,rfl⟩ := J.initial.value (show IU4102.val (J.i p) (J.i j) x from ⟨_,zp,px⟩)
    have eq := (pair_iff _ _ _).mp px
    rw [← pair_up] at eq
    exact (J.initial.mem u t).mpr ((pr u).mpr ⟨up,j,jh,y,
      (pair_iff _ _ _).mpr (J.initial.one _ _ eq)⟩)

theorem spaced_down (J : Inclusion M K) {a L : M.obj}
    (sp : SpacedLadders K.omega (J.i a) (J.i L)) :
    SpacedLadders M.omega a L := by
  constructor
  · intro l la li n
    have dom := sp.omegaSlots _ ((J.initial.mem l a).mpr la)
      ((J.initial.limAbs l).mpr li) (J.i n)
    rw [← J.omega,J.initial.mem] at dom
    constructor
    · rintro ⟨j,nj⟩
      exact dom.mp ⟨J.i j,(J.initial.relAbs _ _ _ _).mpr nj⟩
    · intro nw
      obtain ⟨r,g,lg,gn⟩ := dom.mpr nw
      obtain ⟨f,lf,rfl⟩ := J.initial.value lg
      obtain ⟨j,fj,_⟩ := J.initial.value gn
      exact ⟨j,f,lf,fj⟩
  · intro l l' n n' i la la' ni ni'
    have eq := sp.noOverlap _ _ _ _ _ ((J.initial.mem l a).mpr la)
      ((J.initial.mem l' a).mpr la') ((J.initial.relAbs _ _ _ _).mpr ni)
      ((J.initial.relAbs _ _ _ _).mpr ni')
    exact ⟨J.initial.one _ _ eq.1,J.initial.one _ _ eq.2⟩

end IU4101Rich
