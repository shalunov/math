import InternalRoots1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f Z n j b : M.obj}

/-- Partial sums indexed by the actual omega. The rule is required
    only before n, so the tail can be filled internally by a constant. -/
def Accumulates (M : ZFCModel.{0}) (O ω Q R f n j b u : M.obj) :=
  M.Map u ω R ∧ M.atPair u O Q ∧ ∀ i s x y z v, M.mem i n → s = M.succ i →
    M.atPair j i x → M.atPair b x y → M.atPair u i z → M.atPair u s v → Mult M f z y v

theorem dAccumulates (M : ZFCModel.{0}) (O ω Q R f n j b u : Nat) :
    M.D (fun s => Accumulates M (s O) (s ω) (s Q) (s R) (s f) (s n) (s j) (s b) (s u)) := by
  unfold Accumulates Mult
  sets16410

def ScanStep (M : ZFCModel.{0}) (n j b f x y : M.obj) :=
  ∃ i k z v, x = M.ordered i z ∧ k = M.succ i ∧ y = M.ordered k v ∧
    (M.mem i n → ∃ t r, M.atPair j i t ∧ M.atPair b t r ∧ Mult M f z r v) ∧
    (¬M.mem i n → v = z)

theorem scan_transition (a : RealOp M Q R f Radius.sum) (m : M.Map j n Z)
    (l : M.Map b Z R) (v : M.Product M.omega R X) :
    ∃ F, M.Map F X X ∧ ∀ i z, M.mem i M.omega → M.mem z R →
      ∃ t, M.mem t R ∧ M.app F (M.ordered i z) = M.ordered (M.succ i) t ∧
        (M.mem i n → joinVal M f z (M.app b (M.app j i)) = t) := by
  obtain ⟨_,s⟩ := M.relate X X (push n (push j (push b (M.env f))))
    (fun u => ScanStep M (u 2) (u 3) (u 4) (u 5) (u 0) (u 1))
    (by unfold ScanStep Mult; sets16410)
  change M.Rel X X _ (ScanStep M n j b f) at s
  obtain ⟨F,h,p⟩ := ZFCModel.select s (fun x hx => by
    obtain ⟨i,z,hi,hz,rfl⟩ := (v _).mp hx
    have k := M.laws.infinity.1.2 _ hi
    by_cases e : M.mem i n
    · have q := m.2 _ e
      have t := l.2 _ q.1
      exact ⟨_,prod_hit v k (a.closed hz t.1),i,_,z,_,rfl,rfl,rfl,
        fun _ => ⟨_,_,q.2,t.2,(a.read hz t.1).mpr rfl⟩,fun no => (no e).elim⟩
    exact ⟨_,prod_hit v k hz,i,_,z,z,rfl,rfl,rfl,fun o => (e o).elim,fun _ => rfl⟩)
  refine ⟨F,h,?_⟩
  intro i z hi hz
  have g := prod_hit v hi hz
  obtain ⟨i',_,z',w,d,rfl,e,k,_⟩ := p _ g
  obtain ⟨rfl,rfl⟩ := ordered_inj d
  have y := (h.2 _ g).1
  rw [e] at y
  obtain ⟨_,_,_,hw,q⟩ := (v _).mp y
  obtain ⟨rfl,rfl⟩ := ordered_inj q
  refine ⟨w,hw,e,?_⟩
  intro o
  obtain ⟨t,r,u,x,l'⟩ := k o
  rw [map_at m u,map_at l x]
  exact (a.read hz (pair_domain l x).2).mp l'

end IU1796.History
