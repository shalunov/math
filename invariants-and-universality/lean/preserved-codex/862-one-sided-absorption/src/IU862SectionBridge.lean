import IU862Prescribed

open IU16410 IU823FO IU882
noncomputable section
namespace IU862.Native.Bridge
universe u
open IU822Internal
variable {M : Model.{u}}

open IU862.Native.Arithmetic
open IU823FO (Real)
set_option maxHeartbeats 900000

theorem class_sub (x : Real M) : M.sub (IU823FO.degree x) (C M) := by
  intro z hz
  obtain ⟨y,rfl,_,_⟩ := (degree_spec x _).mp hz
  exact (M.power_spec _ _).mpr y.sub

theorem lifted_class_iff (x y : Real M) :
    liftSet M (IU823FO.degree x) = liftSet M (IU823FO.degree y) ↔
      IU823FO.degree x = IU823FO.degree y := by
  constructor
  · intro h
    have e := congrArg (pull M) h
    rwa [pull_liftSet (class_sub _),pull_liftSet (class_sub _)] at e
  · exact congrArg (liftSet M)

theorem lifted_degree
    (comp : ∀ u v : Real M, TLe u v ↔ turingLe (encode u) (encode v))
    (x : Real M) : degreeOf (liftSet M (IU823FO.degree x)) (encode x) := by
  refine ⟨encode_binary x,fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨y,rfl⟩ := binary_iff.mp (liftSet_sub _ _ hz)
    obtain ⟨r,e,h,k⟩ := (degree_spec x _).mp ((liftSet_real _ y).mp hz)
    obtain rfl := IU823FO.Real.ext e
    exact ⟨(comp _ _).mp k,(comp _ _).mp h⟩
  · rintro ⟨h,k⟩
    obtain ⟨y,rfl⟩ := binary_iff.mp h.1
    exact (liftSet_real _ y).mpr ((degree_spec x _).mpr
      ⟨y,rfl,(comp _ _).mpr k,(comp _ _).mpr h⟩)

theorem lift_test (A : M.obj) :
    ∃ G, ∀ p, M.mem p G ↔ ∃ x y : Real M,
      p = M.ordered (encode x) (liftSet M (IU823FO.degree y)) ∧
      M.mem (M.ordered (IU823FO.degree x) (IU823FO.degree y)) A := by
  let P := fun p => ∃ x y : Real M,
      p = M.ordered (encode x) (liftSet M (IU823FO.degree y)) ∧
      M.mem (M.ordered (IU823FO.degree x) (IU823FO.degree y)) A
  have d : D (base M) P := by
    unfold P
    apply D.exR
    apply D.exR
    have u := (RV.view (V.last (base M))).up
    have v := RV.view (V.last (base M).up)
    exact ((V.root M).up.up.eq ((vEncode u).ord (vLiftSet (V.degree v)))).and
      (((V.degree u).ord (V.degree v)).mem (V.const A))
  obtain ⟨G,g⟩ := sep (ProdObj M (bits M) (M.power (bits M))) d
  refine ⟨G,fun p => (g p).trans ⟨And.right,fun hp => ⟨?_,hp⟩⟩⟩
  obtain ⟨x,y,rfl,_⟩ := hp
  exact (prodObj_spec _ _ _).mpr ⟨encode x, liftSet M (IU823FO.degree y),
    (bits_spec _).mpr (encode_binary _),(M.power_spec _ _).mpr
      (fun _ h => (bits_spec _).mpr (liftSet_sub _ _ h)),rfl⟩

theorem stabilized_row {L A H : M.obj} (l : Ultra M (Deg M) L) (m : Martin M L)
    (c x : Real M)
    (s : ∀ y : Real M, TLe (IU823FO.join c x) y →
      (M.mem (M.ordered (IU823FO.degree x) (IU823FO.degree y)) A ↔ M.mem (encode x) H)) :
    M.mem (encode x) H ↔ Big M L (fun d => M.mem (M.ordered (IU823FO.degree x) d) A) := by
  have d := ((V.const (IU823FO.degree x)).ord (V.root M)).mem (V.const A)
  rw [cone_big l m d]
  constructor
  · exact fun h => ⟨_,fun y hy => (s y hy).mpr h⟩
  · rintro ⟨b,h⟩
    exact (s _ (join_l (IU823FO.join c x) b)).mp (h _ (join_r _ _))

/-- A single internally defined set of degrees has good representatives. No
choice of a representative from each degree is made. -/
theorem represented_image {μ W B : M.obj} (w : RowRepresentsDegreeLaw M μ W)
    (b : M.mem B (ActualBorel M)) (v : IU823FO.read M μ B = CutOne M) :
    ∃ D, M.mem D W ∧ ∀ d, M.mem d D ↔ ∃ r : Real M, M.mem r.v B ∧ IU823FO.degree r = d := by
  have p : D (base M) (fun d => ∃ r : Real M, M.mem r.v B ∧ IU823FO.degree r = d) := by
    apply D.exR
    have u := RV.view (V.last (base M))
    exact (u.v.mem (V.const B)).and ((V.degree u).eq (V.root M).up)
  obtain ⟨D,h⟩ := sep (Deg M) p
  have e (d : M.obj) : M.mem d D ↔ ∃ r : Real M, M.mem r.v B ∧ IU823FO.degree r = d := by
    refine (h d).trans ⟨And.right,fun q => ⟨?_,q⟩⟩
    obtain ⟨r,_,rfl⟩ := q
    exact (deg_spec _).mpr ⟨r,rfl⟩
  refine ⟨D,(w D (fun _ a => ((h _).mp a).1)).mpr ⟨B,b,v,?_⟩,e⟩
  exact fun r hr => (e _).mpr ⟨r,hr,rfl⟩

theorem represented_uniform {μ W L : M.obj} (ad : AD M)
    (l : Ultra M (Deg M) L) (m : Martin M L)
    (prob : BorelProbability M μ) (w : RowRepresentsDegreeLaw M μ W)
    (comp : ∀ u v : Real M, TLe u v ↔ turingLe (encode u) (encode v)) :
    UniformSections M W L := by
  intro A
  obtain ⟨G,g⟩ := lift_test A
  have typed : ∀ p, M.mem p G →
      ∃ r d, binary r ∧ IU822Internal.degree d ∧ p = M.ordered r d := by
    intro p hp
    obtain ⟨x,y,e,_⟩ := (g p).mp hp
    exact ⟨_,_,encode_binary x,⟨_,lifted_degree comp y⟩,e⟩
  obtain ⟨H,_,diag⟩ := prescribed_diagonal ad G typed
  obtain ⟨c,B,b,v,rwG⟩ := diag μ prob
  obtain ⟨D,u,e⟩ := represented_image w b v
  refine ⟨c,D,u,fun d hd r hr y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := (e d).mp hd
  have s (t : Real M) (ht : TLe (IU823FO.join c x) t) :
      M.mem (M.ordered (IU823FO.degree x) (IU823FO.degree t)) A ↔ M.mem (encode x) H := by
    have h := lifted_degree comp t
    apply Iff.trans _ (rwG x hx _ ⟨_,h⟩ ((h.above_iff _).mpr ((comp _ _).mp ht)))
    rw [g]
    constructor
    · exact fun a => ⟨x,t,rfl,a⟩
    · rintro ⟨x',t',q,hq⟩
      obtain ⟨xq,tq⟩ := op_inj q
      obtain rfl := encode_inj xq
      rw [(lifted_class_iff _ _).mp tq]
      exact hq
  have hxy := ((degree_eq _ _).mp hr).2.trans ((join_r c r).trans hy)
  exact (s y (join_le ((join_l c r).trans hy) hxy)).trans (stabilized_row l m c x s)

end IU862.Native.Bridge
end
