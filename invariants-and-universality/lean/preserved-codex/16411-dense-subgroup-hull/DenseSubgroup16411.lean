import DenseDifference16411

/-! Actual finite closure of a dense indexed family inside the model.
No abstract subgroup or universe-scale choice is taken as input. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option maxRecDepth 7600

namespace IU16411.DenseHull
open IU16410 ZFCModel Classical
variable {M : ZFCModel.{0}} (G : GroupCode M)

def GoodStage (M : ZFCModel.{0}) (u e k n : M.obj) : Prop :=
  ∃ X, M.atPair u n X ∧ M.mem e X ∧ M.AtMost X k

private theorem dGoodStage (M : ZFCModel.{0}) (u e k n : Nat) :
    M.D (fun s => GoodStage M (s u) (s e) (s k) (s n)) := by
  unfold GoodStage
  apply D.some
  exact (D.atPair M (u+1) (n+1) 0).both
    ((D.atom M (e+1) 0).both (D.atMost M 0 (k+1)))

private theorem all_stages {A f u k : M.obj} (hk : M.InfiniteCard k)
    (hS : M.mem G.id A) (bA : M.AtMost A k)
    (hf : M.Map f (M.power G.carrier) (M.power G.carrier))
    (move : ∀ X, M.sub X G.carrier → DiffSet G X (M.app f X))
    (hu : M.Map u M.omega (M.power G.carrier)) (run : M.Runs f u A) :
    ∀ n, M.mem n M.omega → M.mem G.id (M.app u n) ∧ M.AtMost (M.app u n) k := by
  have g : ∀ n, M.mem n M.omega → GoodStage M u G.id k n := by
    refine M.induct (push u (push G.id (M.env k)))
      (fun s => GoodStage M (s 1) (s 2) (s 3) (s 0))
      (dGoodStage M 1 2 3 0) ?_ ?_
    · exact ⟨A,run.1,hS,bA⟩
    · intro n hn ih
      obtain ⟨X,p,idX,b⟩ := ih
      have hs : M.sub X G.carrier :=
        (M.laws.power_spec _ _).mp ((pair_domain hu p).2)
      have d := move X hs
      exact ⟨M.app f X,run.2 n X _ _ p (hf.2 _ (pair_domain hu p).2).2 rfl,
        difference_contains G hs idX d _ idX,difference_small G hs d hk b⟩
  intro n hn
  obtain ⟨X,p,x,b⟩ := g n hn
  have e := map_at hu p
  exact ⟨e.symm ▸ x,e.symm ▸ b⟩

def NestedStage (M : ZFCModel.{0}) (u n : M.obj) : Prop :=
  ∀ m X Y, M.mem m n → M.atPair u m X → M.atPair u n Y → M.sub X Y

private theorem dNestedStage (M : ZFCModel.{0}) (u n : Nat) :
    M.D (fun s => NestedStage M (s u) (s n)) := by
  unfold NestedStage
  sets16410

private theorem all_nested {A f u k : M.obj} (hk : M.InfiniteCard k)
    (hS : M.mem G.id A) (bA : M.AtMost A k)
    (hf : M.Map f (M.power G.carrier) (M.power G.carrier))
    (mv : ∀ X, M.sub X G.carrier → DiffSet G X (M.app f X))
    (hu : M.Map u M.omega (M.power G.carrier)) (run : M.Runs f u A) :
    ∀ n, M.mem n M.omega → NestedStage M u n := by
  refine M.induct (M.env u) (fun s => NestedStage M (s 1) (s 0))
    (dNestedStage M 1 0) ?_ ?_
  · exact fun m _ _ hm => (M.laws.empty_spec m hm).elim
  · intro n hn ih m X Y hm x y
    have hb := (M.laws.power_spec _ _).mp (hu.2 n hn).1
    have hI := (all_stages G hk hS bA hf mv hu run n hn).1
    have grow : M.sub (M.app u n) Y := by
      have ey : M.app u (M.succ n) = Y := map_at hu y
      rw [← ey,run_eval M hf hu run n hn]
      exact difference_contains G hb hI (mv _ hb)
    obtain h|rfl := (M.mem_succ n m).mp hm
    · exact fun z hz => grow z (ih _ _ _ h x (hu.2 _ hn).2 z hz)
    · exact fun z hz => grow z ((map_at hu x).symm ▸ hz)

structure HullSet (G : GroupCode M) (t S : M.obj) : Prop where
  subset : M.sub S G.carrier
  unit : M.mem G.id S
  difference : ∀ x y, M.mem x S → M.mem y S → M.mem (diff G x y) S
  dense : ∀ U x, M.mem U t → M.mem x U → ∃ y, M.mem y S ∧ M.mem y U

theorem HullSet.inverse {t S x : M.obj} (h : HullSet G t S) (hx : M.mem x S) :
    M.mem (G.inverse x) S := by
  simpa only [diff,GroupCode.prod,(G.unit_law _ (inverse_mem G (h.subset _ hx))).1] using
    h.difference G.id x h.unit hx

private theorem inverse_inverse {x : M.obj} (hx : M.mem x G.carrier) :
    G.inverse (G.inverse x) = x := by
  let a := G.inverse x
  let b := G.inverse a
  have ha : M.mem a G.carrier := inverse_mem G hx
  have hb : M.mem b G.carrier := inverse_mem G ha
  have ax : G.prod a x = G.id := (G.inv_law x hx).1
  have ba : G.prod b a = G.id := (G.inv_law a ha).1
  calc
    b = G.prod b G.id := (G.unit_law _ hb).2.symm
    _ = G.prod b (G.prod a x) := congrArg (G.prod b) ax.symm
    _ = G.prod (G.prod b a) x := (G.assoc b a x hb ha hx).symm
    _ = x := ba.symm ▸ (G.unit_law _ hx).1

theorem HullSet.product {t S x y : M.obj} (h : HullSet G t S)
    (hx : M.mem x S) (hy : M.mem y S) : M.mem (G.prod x y) S := by
  have p := h.difference x (G.inverse y) hx (h.inverse G hy)
  unfold diff at p
  simpa only [inverse_inverse G (h.subset _ hy)] using p

def StagePoint (M : ZFCModel.{0}) (u n z : M.obj) : Prop :=
  ∃ X, M.atPair u n X ∧ M.mem z X

private theorem stage_point {u n z : M.obj} (hu : M.Map u M.omega (M.power G.carrier))
    (hn : M.mem n M.omega) : StagePoint M u n z ↔ M.mem z (M.app u n) := by
  constructor
  · rintro ⟨X,h,hz⟩
    exact (map_at hu h).symm ▸ hz
  · exact fun h => ⟨_,(hu.2 _ hn).2,h⟩

/-- A checked, actual model object carrying a bounded dense subgroup of
each supplied guest. The generators are the already produced dense
centers, not new ambient points. -/
theorem exists_dense_hull {t A F k : M.obj} (c : IndexedDense G t A F)
    (ha : M.AtMost A k) (hk : M.InfiniteCard k) :
    ∃ S, HullSet G t S ∧ M.AtMost S k := by
  obtain ⟨B,sub,idB,small,dense⟩ := seed G c ha hk
  obtain ⟨f,hf,move⟩ := difference_map G
  obtain ⟨u,hu,run⟩ := iterate M hf ((M.laws.power_spec _ _).mpr sub)
  obtain ⟨S,hS⟩ := M.cut G.carrier (push M.omega (M.env u))
    (fun v => ∃ n, M.mem n (v 1) ∧ StagePoint M (v 2) n (v 0))
    (by unfold StagePoint; sets16410)
  change ∀ x, M.mem x S ↔ M.mem x G.carrier ∧
    ∃ n, M.mem n M.omega ∧ StagePoint M u n x at hS
  have cover (x : M.obj) :
      M.mem x S ↔ ∃ n, M.mem n M.omega ∧ M.mem x (M.app u n) := by
    constructor
    · intro h
      obtain ⟨_,n,hn,hit⟩ := (hS _).mp h
      exact ⟨n,hn,(stage_point G hu hn).mp hit⟩
    · rintro ⟨n,hn,hit⟩
      exact (hS _).mpr ⟨(M.laws.power_spec _ _).mp (hu.2 _ hn).1 _ hit,n,hn,
        (stage_point G hu hn).mpr hit⟩
  have cap := all_stages G hk idB small hf move hu run
  have nest := all_nested G hk idB small hf move hu run
  have subBG : M.sub B S := by
    have e := map_at hu run.1
    exact fun x hx => (cover x).mpr ⟨M.empty,M.laws.infinity.1.1,e.symm ▸ hx⟩
  refine ⟨S,⟨fun x h => ((hS _).mp h).1,subBG _ idB,?_,?_⟩,?_⟩
  · intro x y hx hy
    obtain ⟨n,hn,xn⟩ := (cover x).mp hx
    obtain ⟨m,hm,ym⟩ := (cover y).mp hy
    have joinStage : ∃ j, M.mem j M.omega ∧ M.mem x (M.app u j) ∧ M.mem y (M.app u j) := by
      rcases M.omega_ord.2.2 _ _ hn hm with rfl|lt|gt
      · exact ⟨n,hn,xn,ym⟩
      · exact ⟨m,hm,nest m hm n _ _ lt (hu.2 _ hn).2 (hu.2 _ hm).2 _ xn,ym⟩
      · exact ⟨n,hn,xn,nest n hn m _ _ gt (hu.2 _ hm).2 (hu.2 _ hn).2 _ ym⟩
    obtain ⟨j,hj,b,c⟩ := joinStage
    have eq := run_eval M hf hu run j hj
    refine (cover _).mpr ⟨M.succ j,M.laws.infinity.1.2 _ hj,?_⟩
    rw [eq]
    exact (move _ ((M.laws.power_spec _ _).mp (hu.2 _ hj).1) _).mpr ⟨x,y,b,c,rfl⟩
  · intro U x ht hx
    obtain ⟨y,hy,hit⟩ := dense U x ht hx
    exact ⟨y,subBG _ hy,hit⟩
  · obtain ⟨R,hR⟩ := M.relate M.omega S (M.env u)
      (fun v => StagePoint M (v 2) (v 0) (v 1)) (by unfold StagePoint; sets16410)
    change M.Rel M.omega S R (StagePoint M u) at hR
    have ωle := hk.2.elim (fun e => e.symm ▸ (show M.sub M.omega M.omega from fun _ h => h))
      (hk.1.1.1 _)
    refine cover_bound (r := R) hk (sub_bound ωle) ?_ ?_
    · intro x hx
      obtain ⟨n,hn,hm⟩ := (cover x).mp hx
      exact ⟨n,hn,(hR.2 _ _ hn hx).mpr ((stage_point G hu hn).mpr hm)⟩
    · intro n hn C hC
      refine ZFCModel.trans (sub_bound (b := M.app u n) ?_) (cap n hn).2
      intro x hx
      obtain ⟨hit,p⟩ := (hC x).mp hx
      exact (stage_point G hu hn).mp ((hR.2 _ _ hn hit).mp p)

end IU16411.DenseHull
