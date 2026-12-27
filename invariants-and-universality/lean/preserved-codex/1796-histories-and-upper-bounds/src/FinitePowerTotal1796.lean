import PowerScan1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f Z n j b : M.obj}

theorem accumulation (c : CutLine M Q R) (a : RealOp M Q R f Radius.sum)
    (m : M.Map j n Z) (l : M.Map b Z R) :
    ∃ u, Accumulates M M.empty M.omega Q R f n j b u := by
  obtain ⟨A,v⟩ := M.cartesian M.omega R
  obtain ⟨F,h,t⟩ := scan_transition a m l v
  have z := (c _).mpr (zero_cut a.1)
  obtain ⟨p,y,r⟩ := M.iterate h (prod_hit v M.laws.infinity.1.1 z)
  have init := map_at y r.1
  have row : ∀ i, M.mem i M.omega → ∃ x, M.mem x R ∧ M.app p i = M.ordered i x := by
    have e : ∀ i, M.mem i M.omega → ∃ x w, M.mem x R ∧ w = M.ordered i x ∧ M.atPair p i w := by
      refine M.induct (push R (M.env p)) (fun q => ∃ x w, M.mem x (q 1) ∧
        w = M.ordered (q 0) x ∧ M.atPair (q 2) (q 0) w) (by sets16410) ⟨Q,_,z,rfl,r.1⟩ ?_
      rintro i hi ⟨x,_,hx,rfl,u⟩
      obtain ⟨w,hw,o,_⟩ := t i x hi hx
      have q : M.app p i = M.ordered i x := map_at y u
      have step := M.run_eval h y r i hi
      rw [q,o] at step
      exact ⟨w,_,hw,rfl,step ▸ (y.2 _ (M.laws.infinity.1.2 _ hi)).2⟩
    intro i hi
    obtain ⟨x,_,hx,rfl,u⟩ := e i hi
    exact ⟨x,hx,map_at y u⟩
  obtain ⟨_,q⟩ := M.relate M.omega R (M.env p)
    (fun s => ∃ v, v = M.ordered (s 0) (s 1) ∧ M.atPair (s 2) (s 0) v) (by sets16410)
  obtain ⟨u,k,d⟩ := ZFCModel.select q (fun i hi => by
    obtain ⟨x,hx,e⟩ := row _ hi
    exact ⟨x,hx,_,rfl,e ▸ (y.2 _ hi).2⟩)
  have val (i) (hi : M.mem i M.omega) : M.app p i = M.ordered i (M.app u i) := by
    obtain ⟨_,rfl,o⟩ := d _ hi
    exact map_at y o
  have zero := (ordered_inj ((val _ M.laws.infinity.1.1).symm.trans init)).2
  refine ⟨u,k,zero ▸ (k.2 _ M.laws.infinity.1.1).2,?_⟩
  rintro i _ x r' g w o rfl mj lb ku kv
  have hi := (pair_domain k ku).1
  obtain ⟨w',_,j',e⟩ := t _ _ hi (k.2 _ hi).1
  have step := M.run_eval h y r _ hi
  rw [val _ hi,val _ (M.laws.infinity.1.2 _ hi),j'] at step
  obtain rfl := map_at m mj
  obtain rfl := map_at l lb
  obtain rfl := map_at k ku
  obtain rfl := map_at k kv
  exact (a.read (k.2 _ hi).1 (pair_domain l lb).2).mpr
    ((e o).trans (ordered_inj step).2.symm)

def ListsSupport (M : ZFCModel.{0}) (Z Q b n j : M.obj) :=
  (M.Map j n Z ∧ M.InjOn j n) ∧ ∀ i, M.mem i Z →
    (¬M.atPair b i Q ↔ ∃ v, M.mem v n ∧ M.atPair j v i)

def Total (M : ZFCModel.{0}) (O ω Z Q R f b z : M.obj) :=
  ∃ n j u, M.mem n ω ∧ ListsSupport M Z Q b n j ∧
    Accumulates M O ω Q R f n j b u ∧ M.atPair u n z

theorem dTotal (M : ZFCModel.{0}) (O ω Z Q R f b z : Nat) :
    M.D (fun v => Total M (v O) (v ω) (v Z) (v Q) (v R) (v f) (v b) (v z)) := by
  unfold Total ListsSupport
  repeat first | apply dAccumulates | apply D.atom | apply D.atPair | apply D.injection |
    apply D.graph | apply D.iff | apply D.neg | apply D.imp | apply D.both | apply D.some |
    apply D.every

end IU1796.History
