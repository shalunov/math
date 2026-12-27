import C862Law

/-! Lift arbitrary tape-by-output tests to the internal diagonal theorem.
The first argument is a tape, not its degree. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Client
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

/-- An exact test on graph-coded tapes and graph-coded degree classes. -/
theorem output_test (f H : M.obj) :
    ∃ G, (∀ t, M.mem t G → ∃ r d, IU822Internal.binary r ∧
      IU822Internal.degree d ∧ t = M.ordered r d) ∧
      ∀ r y : Real M, M.atPair G (encode r) (liftSet M (degree y)) ↔
        M.atPair H r.v (read M f (degree y)) := by
  let P := fun t => ∃ x y : Real M,
    t = M.ordered (encode x) (liftSet M (degree y)) ∧
      M.atPair H x.v (read M f (degree y))
  have d : D (base M) P := by
    apply D.exR
    apply D.exR
    let x := (RV.view (V.last (base M))).up
    let y := RV.view (V.last (base M).up)
    exact ((V.root M).up.up.eq ((vEncode x).ord (vLiftSet (V.degree y)))).and
      ((x.v.ord ((V.const f).rd (V.degree y))).mem (V.const H))
  obtain ⟨G,g⟩ := sep (Native.ProdObj M (bits M) (M.power (bits M))) d
  refine ⟨G,fun t h => ?_,fun r y => ?_⟩
  · obtain ⟨x,y,e,_⟩ := ((g t).mp h).2
    exact ⟨_,_,encode_binary x,⟨_,lifted_degree native_turing_equivalence y⟩,e⟩
  constructor
  · intro h
    obtain ⟨x,z,e,a⟩ := ((g _).mp h).2
    obtain ⟨i,j⟩ := op_inj (M:=M) e
    obtain rfl := encode_inj i
    rwa [(lifted_class_iff _ _).mp j]
  intro h
  refine (g _).mpr ⟨?_,r,y,rfl,h⟩
  exact (Native.prodObj_spec _ _ _).mpr ⟨_,_,(bits_spec _).mpr (encode_binary r),
    (M.power_spec _ _).mpr (fun _ z => (bits_spec _).mpr (liftSet_sub _ _ z)),rfl⟩

theorem row_cone {L W f : M.obj} (m : Martin M L)
    (g : Maps M (Deg M) (Deg M) f) (p : Pushes M (Deg M) L (Deg M) W f)
    (H : M.obj) (r : Real M) :
    M.mem (IU851.row M (Deg M) H r.v) W ↔
      ∃ b : Real M, ∀ y, TLe b y → M.atPair H r.v (read M f (degree y)) := by
  rw [p _ (IU851.row_sub _ _ _),m _ (inv_sub _ _ _)]
  apply exists_congr
  intro b
  apply forall_congr'
  intro y
  apply imp_congr_right
  intro _
  have t := (deg_spec _).mpr ⟨y,rfl⟩
  rw [inv_spec,and_iff_right t,IU851.mem_row,and_iff_right (g.2 _ t)]

/-- The exceptional set is null for the *given* §851 coin. The diagonal
threshold works for all dominating degrees at once on every other tape. -/
theorem diagonal_rows {L W f coin : M.obj} (ad : AD M) (c : IU851.Fair M coin)
    (m : Martin M L)
    (g : Maps M (Deg M) (Deg M) f) (p : Pushes M (Deg M) L (Deg M) W f)
    (H : M.obj) :
    ∃ (b : Real M) (Z : M.obj), IU851.Borel M Z ∧ read M coin Z = M.empty ∧
      ∀ r : Real M, ¬ M.mem r.v Z → ∀ y, TLe (join b r) y →
        (M.atPair H r.v (read M f (degree y)) ↔
          M.mem (IU851.row M (Deg M) H r.v) W) := by
  obtain ⟨G,t,h⟩ := output_test f H
  obtain ⟨R,_,a⟩ := prescribed_diagonal ad G t
  obtain ⟨μ,n⟩ := native_fair_exists ad
  obtain ⟨b,B,u,v,w⟩ := a μ n.1
  let Z := ClopenDiff M (C M) B
  have z := (IU851.Join.actual_borel Z).mp ((actualBorel_sigma M).2.2.1 _ u)
  have e := IU851.Join.provider_unique (IU851.Join.coin_encode c) (IU851.Join.withPairs_coin n)
  have zero : read M coin Z = M.empty := by
    rw [IU851.Join.null_transport c.1 Z z,e,IU851.Join.withPairs_null n.1 z]
    exact complementary_zero n.1 u v
  refine ⟨b,Z,z,zero,fun r hr y hy => ?_⟩
  have rb : M.mem r.v B := byContradiction fun miss => hr
    ((clopenDiff_spec _ _ _).mpr ⟨(C_spec _).mpr ⟨r,rfl⟩,miss⟩)
  have test (x : Real M) (hx : TLe (join b r) x) :
      M.atPair H r.v (read M f (degree x)) ↔ M.mem (encode r) R := by
    have q := lifted_degree native_turing_equivalence x
    exact (h r x).symm.trans (w r rb _ ⟨_,q⟩
      ((q.above_iff _).mpr ((native_turing_equivalence _ _).mp hx)))
  rw [row_cone m g p H r,test _ hy]
  constructor
  · exact fun a => ⟨_,fun x hx => (test x hx).mpr a⟩
  rintro ⟨d,k⟩
  exact (test _ (join_l (join b r) d)).mp (k _ (join_r _ _))

end IU862.Client
end
