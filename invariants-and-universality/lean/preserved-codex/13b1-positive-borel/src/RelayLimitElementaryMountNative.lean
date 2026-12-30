import RelayLimitFullElementaryNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def LimitMountRow (M : ZFCModel.{0}) (f c i r : M.obj) :=
  ∀ x y, M.atPair r x y ↔ ∃ p u, p = M.ordered i x ∧ M.atPair f p u ∧ M.atPair c u y

theorem actual_limit_mount_from_collapse {L J P U f μ T c A : M.obj}
    (d : ActualElementaryDiagram M L J)
    (raw : ∀ p, M.mem p P ↔ RawStagePoint M L p)
    (fm : M.Map f P U) (fo : M.Onto f P U)
    (eq : ∀ i k x y, M.mem i M.omega → M.mem k M.omega →
        M.mem x (M.app L i) → M.mem y (M.app L k) →
        (M.app f (M.ordered i x) = M.app f (M.ordered k y) ↔ LimitEvent M L J true i x k y))
    (mem : ∀ i k x y, M.mem i M.omega → M.mem k M.omega →
        M.mem x (M.app L i) → M.mem y (M.app L k) →
        (M.atPair μ (M.app f (M.ordered i x)) (M.app f (M.ordered k y)) ↔ LimitEvent M L J false i x k y))
    (cm : M.Map c U T) (co : M.Onto c U T) (ci : M.InjOn c U)
    (sense : ∀ u v, M.mem u U → M.mem v U → (M.atPair μ u v ↔ M.mem (M.app c u) (M.app c v)))
    (bound : ∀ k, M.mem k M.omega → M.sub (M.app L k) A) :
    ∃ C B, ActualLimitMount M L J T C B ∧
      ∀ i, M.mem i M.omega → LimitMountRow M f c i (M.app B i) := by
  obtain ⟨P',p'⟩ := M.cartesian A T
  let C := M.power P'
  have lift {i x : M.obj} (iw : M.mem i M.omega) (xi : M.mem x (M.app L i)) :
      M.mem (M.ordered i x) P := (raw _).mpr ⟨i,x,iw,xi,rfl⟩
  have rows i (iw : M.mem i M.omega) :
      ∃ r, M.mem r C ∧ LimitMountRow M f c i r := by
    obtain ⟨r,rp⟩ := M.relate (M.app L i) T (push i (push f (M.env c)))
      (fun q => ∃ p u, p = M.ordered (q 2) (q 0) ∧ M.atPair (q 3) p u ∧ M.atPair (q 4) u (q 1))
      (by sets16410)
    change M.Rel (M.app L i) T r (fun x y => ∃ p u, p = M.ordered i x ∧ M.atPair f p u ∧ M.atPair c u y) at rp
    refine ⟨r,(M.laws.power_spec _ _).mpr (fun z zz => by
      obtain ⟨x,y,xl,yt,rfl⟩ := rp.1 _ zz
      exact (p' _).mpr ⟨x,y,bound _ iw _ xl,yt,rfl⟩),?_⟩
    intro x y
    constructor
    · intro h
      obtain ⟨u,v,ul,vt,e⟩ := rp.1 _ h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
      exact (rp.2 _ _ ul vt).mp h
    · rintro ⟨p,u,rfl,pu,uy⟩
      obtain ⟨j,z,jw,zj,e⟩ := (raw _).mp (pair_domain fm pu).1
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
      exact (rp.2 _ _ zj (pair_domain cm uy).2).mpr ⟨_,_,rfl,pu,uy⟩
  obtain ⟨R,r⟩ := M.relate M.omega C (push f (M.env c))
    (fun q => LimitMountRow M (q 2) (q 3) (q 0) (q 1)) (by unfold LimitMountRow; sets16410)
  change M.Rel M.omega C R (LimitMountRow M f c) at r
  obtain ⟨B,bm,br⟩ := select r rows
  have value {i x y : M.obj} (iw : M.mem i M.omega) (xy : M.atPair (M.app B i) x y) :
      M.mem x (M.app L i) ∧ M.mem y T ∧ M.app c (M.app f (M.ordered i x)) = y := by
    obtain ⟨p,u,rfl,pu,uy⟩ := (br _ iw _ _).mp xy
    obtain ⟨j,z,jw,zl,e⟩ := (raw _).mp (pair_domain fm pu).1
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact ⟨zl,(pair_domain cm uy).2,(congrArg (M.app c) (map_at fm pu)).trans (map_at cm uy)⟩
  have limit_self_stage {i x y : M.obj} (iw : M.mem i M.omega)
      (xi : M.mem x (M.app L i)) (yi : M.mem y (M.app L i)) (b : Bool) :
      LimitEvent M L J b i x i y ↔ LimitTest M b x y := by
    obtain ⟨a,aa⟩ := d.arrow _ _ iw iw (.inl rfl)
    have h := (limit_event_at_arbitrary_receiver (same := b) d iw iw iw (.inl rfl) (.inl rfl) xi yi).trans
      (event_at_given_stage (same := b) d iw iw iw (.inl rfl) (.inl rfl) aa aa xi yi)
    rwa [actual_diagram_loop_id d iw aa _ xi,actual_diagram_loop_id d iw aa _ yi] at h
  have stage i (iw : M.mem i M.omega) : AttemptAtomic M (M.app B i) (M.app L i) T := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro p pp
      obtain ⟨x,y,xa,yt,rfl⟩ := (p' _).mp ((M.laws.power_spec _ _).mp (bm.2 _ iw).1 _ pp)
      have v := value iw pp
      exact ⟨x,y,v.1,v.2.1,rfl⟩
    · intro x xi
      have px := (fm.2 _ (lift iw xi))
      have ux := cm.2 _ px.1
      refine ⟨_,ux.1,(br _ iw _ _).mpr ⟨_,_,rfl,px.2,ux.2⟩,?_⟩
      intro y h
      exact (value iw h).2.2.symm
    · intro x y u v xu yv
      obtain ⟨xi,_,ux⟩ := value iw xu
      obtain ⟨yi,_,vy⟩ := value iw yv
      have xx := (fm.2 _ (lift iw xi)).1
      have yy := (fm.2 _ (lift iw yi)).1
      rw [← ux,← vy]
      refine ⟨?_,(limit_self_stage iw xi yi false).symm.trans
        ((mem _ _ _ _ iw iw xi yi).symm.trans (sense _ _ xx yy))⟩
      exact (limit_self_stage iw xi yi true).symm.trans
        ((eq _ _ _ _ iw iw xi yi).symm.trans ⟨congrArg (M.app c),ci _ _ xx yy⟩)
  have eval i x (iw : M.mem i M.omega) (xi : M.mem x (M.app L i)) :
      M.app (M.app B i) x = M.app c (M.app f (M.ordered i x)) :=
    (value iw ((stage _ iw).1.map.2 _ xi).2).2.2.symm
  refine ⟨C,B,⟨bm,stage,?_,?_⟩,br⟩
  · intro i k a x iw kw ik aa xi
    have yk := (d.admissible _ _ _ iw kw ik aa).1.2 _ xi
    rw [eval _ _ kw yk.1,eval _ _ iw xi]
    apply congrArg (M.app c)
    symm
    apply (eq _ _ _ _ iw kw xi yk.1).mpr
    obtain ⟨b,bb⟩ := d.arrow _ _ kw kw (.inl rfl)
    exact ⟨k,(event_at_given_stage d iw kw kw ik (.inl rfl) aa bb xi yk.1).mpr
      (show M.app a x = M.app b (M.app a x) from (actual_diagram_loop_id d kw bb _ yk.1).symm)⟩
  · intro y yt
    obtain ⟨u,uU,uy⟩ := co _ yt
    obtain ⟨p,pp,pu⟩ := fo _ uU
    obtain ⟨i,x,iw,xi,rfl⟩ := (raw _).mp pp
    exact ⟨i,x,iw,xi,(eval _ _ iw xi).trans ((congrArg (M.app c) pu).trans uy)⟩

end IU13B2.Dyadic.InternalTree.Loom
