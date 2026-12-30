import RelayDirectedLimitRelationBooleanNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.InternalTree.SyntaxAll
open IU13B2.Dyadic.InternalTree.Rise (graph_mapF)
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def DirectedStockedLimitTail (M : ZFCModel.{0}) (w O base n L K B T V a b : M.obj) :=
  ∃ G, M.Map G w V ∧
    (∀ k X D, M.mem k w → M.atPair K k X → M.atPair G k D → M.sub D X) ∧
    DirectedLimitRelationTail M w O base n L K G B T a b

theorem directed_stocked_limit_tail_form (w O base n L K B T V a b : Nat) :
    Uniform (fun M s => DirectedStockedLimitTail M (s w) (s O) (s base) (s n) (s L) (s K)
      (s B) (s T) (s V) (s a) (s b)) := by
  unfold DirectedStockedLimitTail
  repeat first | apply directed_limit_relation_tail_form | apply graph_mapF | apply subF | apply SyntaxAll.entryF | apply memF | apply con | apply toF | apply allF | apply exF

theorem actual_directed_limit_closed_relations {I O n L J T C B i K U V W A Y : M.obj}
    (dr : CodedDirected M I O) (d : ActualDirectedElementaryDiagram M I O L J) (mount : ActualDirectedLimitMount M I O L J T C B)
    (lm : M.Map L I U) (km : M.Map K I V)
    (bd : ∀ j, M.mem j I → M.sub (M.app L j) A)
    (code : ∀ j, M.mem j I → codes M n (M.app L j) (M.app K j))
    (ksub : ∀ j, M.mem j I → M.sub (M.app K j) W)
    (ct : codes M n T Y) (iw : M.mem i I) (nw : M.mem n M.omega) :
    ∃ R, Closed M n (M.app L i) T (M.app K i) Y R ∧
      ∀ a b, M.atPair R a b → DirectedStockedLimitTail M I O i n L K B T (M.power W) a b := by
  obtain ⟨R,rr⟩ := M.relate (M.power (M.app K i)) (M.power Y)
    (push I (push O (push i (push n (push L (push K (push B (push T (M.env (M.power W))))))))))
    (fun q => DirectedStockedLimitTail M (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 8) (q 9) (q 10) (q 0) (q 1))
    (by obtain ⟨φ,h⟩ := directed_stocked_limit_tail_form 5 6 7 8 9 10 11 12 13 0 1; exact ⟨φ,h M⟩)
  change M.Rel (M.power (M.app K i)) (M.power Y) R
    (DirectedStockedLimitTail M I O i n L K B T (M.power W)) at rr
  have get {a b : M.obj} (ab : M.atPair R a b) :
      DirectedStockedLimitTail M I O i n L K B T (M.power W) a b := by
    obtain ⟨x,y,xk,yy,e⟩ := rr.1 _ ab
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact (rr.2 _ _ xk yy).mp ab
  have register {a b G : M.obj} (bm : M.sub b Y) (gm : M.Map G I (M.power W))
      (sub : ∀ j, M.mem j I → M.sub (M.app G j) (M.app K j))
      (h : DirectedLimitRelationTail M I O i n L K G B T a b) : M.atPair R a b := by
    have root := map_at gm h.2.1
    refine (rr.2 _ _ ((M.laws.power_spec _ _).mpr (root ▸ sub _ iw)) ((M.laws.power_spec _ _).mpr bm)).mpr ?_
    refine ⟨G,gm,?_,h⟩
    intro k X D kw kX kD
    rw [← map_at km kX,← map_at gm kD]
    exact sub _ kw
  have unpack {G : M.obj} (gm : M.Map G I (M.power W))
      (all : ∀ k X D, M.mem k I → M.atPair K k X → M.atPair G k D → M.sub D X) :
      ∀ k, M.mem k I → M.sub (M.app G k) (M.app K k) :=
    fun k kw => all _ _ _ kw (km.2 _ kw).2 (gm.2 _ kw).2
  have emp : M.mem M.empty (M.power W) := (M.laws.power_spec _ _).mpr
    (fun x xx => (M.laws.empty_spec x xx).elim)
  obtain ⟨Z,z⟩ := intrinsic_seed_constant_map (D := I) emp
  have zz : ∀ j, M.mem j I → M.sub (M.app Z j) (M.app K j) := by
    intro j jw x hx
    rw [map_at z.1.map (z.2 _ jw)] at hx
    exact (M.laws.empty_spec _ hx).elim
  refine ⟨R,⟨?_,?_,?_,?_⟩,fun _ _ h => get h⟩
  · intro p q pp qq a b h
    rcases h with ⟨ax,by'⟩|⟨ax,by'⟩
    · obtain ⟨G,gm,raw⟩ := actual_directed_stage_operation_roster .equal lm km z.1.map z.1.map
        code ksub (i := p) (j := q) ⟨pp,qq⟩ zz
      have stage k (kw : M.mem k I) := (atom_code (code _ kw) pp qq True).mp (raw _ kw)
      have eq : M.app G i = a := M.laws.ext _ _ (fun x => (stage _ iw x).trans (ax _).symm)
      have h := actual_directed_limit_atomic_tail mount lm km gm code ct iw pp qq stage by'
      exact register (fun x bx => ((by' _).mp bx).1) gm
        (fun k kw x xx => ((stage _ kw _).mp xx).1) (eq ▸ h)
    · obtain ⟨G,gm,raw⟩ := actual_directed_stage_operation_roster .member lm km z.1.map z.1.map
        code ksub (i := p) (j := q) ⟨pp,qq⟩ zz
      have stage k (kw : M.mem k I) := (atom_code (code _ kw) pp qq False).mp (raw _ kw)
      have eq : M.app G i = a := M.laws.ext _ _ (fun x => (stage _ iw x).trans (ax _).symm)
      have h := actual_directed_limit_atomic_tail mount lm km gm code ct iw pp qq stage by'
      exact register (fun x bx => ((by' _).mp bx).1) gm
        (fun k kw x xx => ((stage _ kw _).mp xx).1) (eq ▸ h)
  · intro a b ab a' b' aa bb
    obtain ⟨G,gm,sub,h⟩ := get ab
    have root := map_at gm h.2.1
    obtain ⟨G',gm',raw⟩ := actual_directed_stage_operation_roster .negate lm km gm gm code ksub
      (i := M.empty) (j := M.empty) trivial (unpack gm sub)
    have stage k (kw : M.mem k I) : IU13B1.Large.minus M (M.app K k) (M.app G k) (M.app G' k) := raw _ kw
    have eq : M.app G' i = a' := M.laws.ext _ _ (fun x => (stage _ iw x).trans (root ▸ (aa _).symm))
    have out := actual_directed_limit_negate_tail lm km gm gm' code ct iw h stage bb
    exact register (fun x hx => ((bb _).mp hx).1) gm' (fun k kw x xx => ((stage _ kw _).mp xx).1) (eq ▸ out)
  · intro a b c e ab ce a' b' aa bb
    obtain ⟨G,gm,sub,h⟩ := get ab
    obtain ⟨H,hm,_sub',h'⟩ := get ce
    have root := map_at gm h.2.1
    have root' := map_at hm h'.2.1
    obtain ⟨G',gm',raw⟩ := actual_directed_stage_operation_roster .intersect lm km gm hm code ksub
      (i := M.empty) (j := M.empty) trivial (unpack gm sub)
    have stage k (kw : M.mem k I) : IU13B1.Large.meet M (M.app G k) (M.app H k) (M.app G' k) := raw _ kw
    have eq : M.app G' i = a' := by
      apply M.laws.ext
      intro x
      have t := stage _ iw x
      rw [root,root'] at t
      exact t.trans (aa _).symm
    have out := actual_directed_limit_meet_tail lm km gm hm gm' code iw h h' stage bb
    have ysub x (xx : M.mem x b') : M.mem x Y := by
      have xb := ((bb _).mp xx).1
      obtain ⟨x',y',xp,yp,e⟩ := rr.1 _ ab
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
      exact (M.laws.power_spec _ _).mp yp _ xb
    exact register ysub gm' (fun k kw x xx => unpack gm sub _ kw _ ((stage _ kw _).mp xx).1) (eq ▸ out)
  · intro p pp a b ab a' b' aa bb
    obtain ⟨G,gm,sub,h⟩ := get ab
    have root := map_at gm h.2.1
    obtain ⟨G',gm',raw⟩ := actual_directed_stage_operation_roster .project lm km gm gm code ksub
      (i := p) (j := p) pp (unpack gm sub)
    have stage k (kw : M.mem k I) : IU13B1.Large.project M n (M.app L k)
      (M.app G k) p (M.app G' k) := raw _ kw
    have eq : M.app G' i = a' := by
      apply M.laws.ext
      intro x
      have t := stage _ iw x
      rw [root] at t
      exact t.trans (aa _).symm
    have out := actual_directed_limit_project_tail dr d mount lm km gm gm' bd code nw pp iw h stage bb
    have ysub x (xx : M.mem x b') : M.mem x Y := by
      obtain ⟨t,tb,col⟩ := (bb _).mp xx
      exact (ct _).mpr col.1
    have ssub k (kw : M.mem k I) x (xx : M.mem x (M.app G' k)) : M.mem x (M.app K k) := by
      obtain ⟨t,tb,col⟩ := (stage _ kw _).mp xx
      exact (code _ kw _).mpr col.1
    exact register ysub gm' ssub (eq ▸ out)

theorem actual_directed_limit_mount_elementary {I O L J T C B A U i : M.obj}
    (dr : CodedDirected M I O) (d : ActualDirectedElementaryDiagram M I O L J) (mount : ActualDirectedLimitMount M I O L J T C B)
    (lm : M.Map L I U) (bd : ∀ k, M.mem k I → M.sub (M.app L k) A)
    (iw : M.mem i I) :
    Elementary M (M.app L i) T (M.app B i) := by
  let atom := mount.stage _ iw
  let bm := atom.1.map
  refine ⟨bm,?_,?_⟩
  · intro x y xx yy eq
    exact (atom.2 _ _ _ _ (bm.2 _ xx).2 (bm.2 _ yy).2).1.mpr eq
  · intro n nw X Y ca ct a b hr s t ss tt same
    obtain ⟨K,V,W,km,code,bounds⟩ := actual_directed_limit_tuple_stocks (n := n) lm bd
    have eq : M.app K i = X := M.laws.ext _ _ (fun x => (code _ iw _).trans (ca _).symm)
    obtain ⟨R,rc,reads⟩ := actual_directed_limit_closed_relations dr d mount lm km bd code bounds ct iw nw
    have hx : Closed M n (M.app L i) T X Y R := eq ▸ rc
    obtain ⟨G,gm,_,h⟩ := reads _ _ (hr _ hx)
    have root := map_at gm h.2.1
    have read := actual_directed_limit_relation_evaluation mount km gm code h iw (dr.reflexive _ iw) ((ca _).mp ss)
      ((ct _).mp tt) same
    rwa [root] at read

end IU13B2.Dyadic.InternalTree.Loom
