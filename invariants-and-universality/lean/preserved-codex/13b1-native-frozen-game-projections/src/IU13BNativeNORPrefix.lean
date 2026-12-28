import IU13BNativeNORCodebook

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

namespace IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Wadge

variable {M : ZFCModel.{0}}
variable {A I z B D L K t b x u t' b' : M.obj}
variable (c : Codebook M A I z B D)
include c

theorem read_near {n v y : M.obj} (hy : M.mem y A) (hi : M.mem (M.app I y) n)
    (bm : M.Map b M.omega M.omega) (cm : M.Map b' M.omega M.omega)
    (e : extendsAt M n b b') : Read M I b y v ↔ Read M I b' y v :=
  (read_at c bm hy).trans (by rw [e _ hi,read_at c cm hy])

/-- Failure of a positive NOR test is detected by either one input bit
or one child label, as a prefix obstruction in the original model. -/
theorem clear_fail_prefix
    (tr : real M t) (bm : M.Map b M.omega M.omega)
    (bad : ¬Clear M A L K I z t b x) :
    ∃ j n, M.mem j M.omega ∧ M.mem n M.omega ∧
      ∀ t' b', M.Map b' M.omega M.omega → same M j t t' → extendsAt M n b b' →
        ¬Clear M A L K I z t' b' x := by
  have eω := M.laws.infinity.1.1
  unfold Clear at bad
  rcases not_and_or.mp bad with bit|child
  · obtain ⟨i,it,ki⟩ := not_not.mp bit
    have ii := (M.laws.power_spec _ _).mp tr _ it
    refine ⟨M.succ i,M.empty,M.laws.infinity.1.2 _ ii,eω,?_⟩
    intro a b' _ sa _ fail
    exact fail.1 ⟨i,(sa _ ((M.mem_succ _ _).mpr (.inr rfl))).mp it,ki⟩
  · obtain ⟨y,yA,xy,read⟩ := not_not.mp child
    have i := (c.idx.2 _ yA).1
    refine ⟨M.empty,M.succ (M.app I y),eω,M.laws.infinity.1.2 _ i,?_⟩
    intro a b' b'm _ near fail
    exact fail.2 ⟨y,yA,xy,(read_near c yA ((M.mem_succ _ _).mpr (.inr rfl)) bm b'm near).mp read⟩

/-- A fixed negative code designates at most one input bit or one child.
If it is incorrect, that failure is also a finite prefix obstruction. -/
theorem reject_fail_prefix
    (bm : M.Map b M.omega M.omega)
    (bad : ¬Rejects M A L K I z B D t b x u) :
    ∃ j n, M.mem j M.omega ∧ M.mem n M.omega ∧
      ∀ t' b', M.Map b' M.omega M.omega → same M j t t' → extendsAt M n b b' →
        ¬Rejects M A L K I z B D t' b' x u := by
  have eω := M.laws.infinity.1.1
  by_cases bt : ∃ i, M.atPair B i u
  · obtain ⟨i,ei⟩ := bt
    have iw := (pair_domain c.bits ei).1
    have e := map_at c.bits ei
    refine ⟨M.succ i,M.empty,M.laws.infinity.1.2 _ iw,eω,?_⟩
    intro a b' _ near _ h
    rcases h with ⟨j,ja,k,ej⟩|⟨y,j,_,_,_,ej,_⟩
    · have ji := c.injectBits _ _ (pair_domain c.bits ej).1 iw ((map_at c.bits ej).trans e.symm)
      subst j
      exact bad (.inl ⟨i,(near _ ((M.mem_succ _ _).mpr (.inr rfl))).mpr ja,k,ei⟩)
    · exact c.different _ _ iw (pair_domain c.children ej).1 (e.trans (map_at c.children ej).symm)
  by_cases ch : ∃ y, M.mem y A ∧ M.atPair D (M.app I y) u
  · obtain ⟨y,yA,ey⟩ := ch
    have yw := (c.idx.2 _ yA).1
    have ye := map_at c.children ey
    refine ⟨M.empty,M.succ (M.app I y),eω,M.laws.infinity.1.2 _ yw,?_⟩
    intro a b' b'm _ near h
    rcases h with ⟨i,_,_,ei⟩|⟨q,j,qA,xq,qi,ej,hit⟩
    · exact bt ⟨i,ei⟩
    · have jy := c.injectChildren _ _ (pair_domain c.children ej).1 yw
        ((map_at c.children ej).trans ye.symm)
      have qy := c.idxInj _ _ qA yA ((map_at c.idx qi).trans jy)
      subst q
      exact bad (.inr ⟨_,_,yA,xq,(c.idx.2 _ yA).2,ey,
        (read_near c yA ((M.mem_succ _ _).mpr (.inr rfl)) bm b'm near).mpr hit⟩)
  refine ⟨M.empty,M.empty,eω,eω,?_⟩
  intro a b' _ _ _ h
  rcases h with ⟨i,_,_,e⟩|⟨y,j,yA,_,ij,ej,_⟩
  · exact bt ⟨i,e⟩
  · exact ch ⟨y,yA,(map_at c.idx ij).symm ▸ ej⟩

/-- A violation anywhere in the countable NOR certificate is caught
in one pair of finite prefixes, with no external finiteness assumption. -/
theorem invalid_open
    (tr : real M t) (bm : M.Map b M.omega M.omega)
    (bad : ¬Valid M A L K I z B D t b) :
    ∃ j n, M.mem j M.omega ∧ M.mem n M.omega ∧
      ∀ t' b', M.Map b' M.omega M.omega → same M j t t' → extendsAt M n b b' →
        ¬Valid M A L K I z B D t' b' := by
  apply Classical.byContradiction
  intro nonopen
  apply bad
  intro y yA u read
  have i := (c.idx.2 _ yA).1
  have iHi := M.laws.infinity.1.2 _ i
  have iSucc : M.mem (M.app I y) (M.succ (M.app I y)) := (M.mem_succ _ _).mpr (.inr rfl)
  have liftOp
      (j n : M.obj) (jw : M.mem j M.omega) (nw : M.mem n M.omega)
      (e : ∀ t' b', M.Map b' M.omega M.omega → same M j t t' → extendsAt M n b b' →
        Read M I b' y u → ¬Valid M A L K I z B D t' b') : False := by
    obtain ⟨m,mw,s₁,s₂⟩ := two_lengths nw iHi
    apply nonopen ⟨j,m,jw,mw,?_⟩
    intro t' b' b'm s p
    exact e _ _ b'm s (fun _ q => p _ (s₁ _ q))
      ((read_near c yA (s₂ _ iSucc) bm b'm p).mp read)
  constructor
  · intro e
    apply Classical.byContradiction
    intro fail
    obtain ⟨j,n,jw,nw,point⟩ := clear_fail_prefix c tr bm fail
    exact liftOp _ _ jw nw (fun t' b' b'm s ne rd vd =>
      point _ _ b'm s ne ((vd _ yA _ rd).1 e))
  · intro no
    apply Classical.byContradiction
    intro fail
    obtain ⟨j,n,jw,nw,point⟩ := reject_fail_prefix c bm fail
    exact liftOp _ _ jw nw (fun t' b' b'm s ne rd vd =>
      point _ _ b'm s ne ((vd _ yA _ rd).2 no))

end IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
