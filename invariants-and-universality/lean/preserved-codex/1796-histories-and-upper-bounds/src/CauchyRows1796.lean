import DiagonalTests1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (E : GroupCode M) {Q d f P N W : M.obj}

def CauchyRow (M : ZFCModel.{0}) (d f : M.obj) :=
  ∀ r : Radius M, ∃ n, M.mem n M.omega ∧
    ∀ i j, M.mem i M.omega → M.mem j M.omega → M.mem n i → M.mem n j →
      r.small d (M.app f i) (M.app f j)

def RowLimit (M : ZFCModel.{0}) (d f x : M.obj) :=
  ∀ r : Radius M, ∃ n, M.mem n M.omega ∧
    ∀ i, M.mem i M.omega → M.mem n i → r.small d (M.app f i) x

def SeqComplete (d : M.obj) :=
  ∀ f, M.Map f M.omega E.carrier → CauchyRow M d f →
    ∃ x, M.mem x E.carrier ∧ RowLimit M d f x

def CutComplete (d : M.obj) := ∃ b, NormDistance E d b ∧ SeqComplete E b

theorem enumerate_radii (q : Fractions M Q) :
    ∃ P, M.Map P M.omega Q ∧ M.Onto P M.omega Q := by
  obtain ⟨Q',t,n⟩ := fractions M
  have e := M.laws.ext Q' Q (fun z => (t z).trans (q z).symm)
  subst Q'
  exact enumerate (q.has (twoRadius M)) n

def TailControl (M : ZFCModel.{0}) (P d f N : M.obj) :=
  ∀ n, M.mem n M.omega → ∀ i j, M.mem i M.omega → M.mem j M.omega →
    M.mem (M.app N n) i → M.mem (M.app N n) j → Test M d (M.app f i) (M.app f j) (M.app P n)

theorem tail_control (q : Fractions M Q) (p : M.Map P M.omega Q) (m : M.Map f M.omega X)
    (v : CauchyRow M d f) : ∃ N, M.Map N M.omega M.omega ∧ TailControl M P d f N := by
  obtain ⟨L,l⟩ := M.relate M.omega M.omega (push P (push f (M.env d)))
    (fun s => ∀ r i j x y, M.atPair (s 2) (s 0) r → M.atPair (s 3) i x →
      M.atPair (s 3) j y → M.mem (s 1) i → M.mem (s 1) j → Test M (s 4) x y r)
    (by unfold Test; sets16410)
  change M.Rel M.omega M.omega L (fun n k => ∀ r i j x y, M.atPair P n r → M.atPair f i x →
    M.atPair f j y → M.mem k i → M.mem k j → Test M d x y r) at l
  obtain ⟨N,t,a⟩ := ZFCModel.select l (fun n hn => by
    obtain ⟨r,e⟩ := (q _).mp (p.2 _ hn).1
    obtain ⟨k,hk,h⟩ := v r
    refine ⟨k,hk,?_⟩
    intro u i j x y c s b l' r'
    rw [← map_at m s,← map_at m b,← map_at p c,← e]
    exact test_iff.mpr (h _ _ (pair_domain m s).1 (pair_domain m b).1 l' r'))
  exact ⟨N,t,fun n hn i j hi hj => a _ hn _ _ _ _ _ (p.2 _ hn).2 (m.2 _ hi).2 (m.2 _ hj).2⟩

theorem ball_probes (p : M.Map P M.omega Q) (c : M.Map N M.omega M.omega)
    (m : M.Map f M.omega W) (rows : ∀ y, M.mem y W → M.Map y M.omega X) (d : M.obj) :
    ∃ L, ∀ n i x, M.mem n M.omega → M.mem i M.omega → M.mem x X →
      (Probe M L n i x ↔ Test M d (M.app (M.app f (M.succ (M.app N n))) i) x (M.app P n)) := by
  obtain ⟨A,k⟩ := M.cartesian M.omega M.omega
  obtain ⟨L,b⟩ := M.relate A X (push P (push N (push f (M.env d))))
    (fun s => ∃ n i r j l y a, s 0 = M.ordered n i ∧ M.atPair (s 2) n r ∧ M.atPair (s 3) n j ∧
      l = M.succ j ∧ M.atPair (s 4) l y ∧ M.atPair y i a ∧ Test M (s 5) a (s 1) r)
    (by unfold Test; sets16410)
  change M.Rel A X L (fun z x => ∃ n i r j l y a, z = M.ordered n i ∧ M.atPair P n r ∧
    M.atPair N n j ∧ l = M.succ j ∧ M.atPair f l y ∧ M.atPair y i a ∧ Test M d a x r) at b
  refine ⟨L,?_⟩
  intro n i x hn hi hx
  have e := m.2 _ (M.laws.infinity.1.2 _ (c.2 _ hn).1)
  have t := rows _ e.1
  constructor
  · rintro ⟨_,rfl,j⟩
    obtain ⟨_,_,r,j',_,y,a,s,u,v,rfl,g,l,h⟩ := (b.2 _ _ (prod_hit k hn hi) hx).mp j
    obtain ⟨rfl,rfl⟩ := ordered_inj s
    rw [← map_at c v] at g
    rw [← map_at m g] at l
    rw [map_at p u,map_at t l]
    exact h
  · intro h
    exact ⟨_,rfl,(b.2 _ _ (prod_hit k hn hi) hx).mpr
      ⟨_,_,_,_,_,_,_,rfl,(p.2 _ hn).2,(c.2 _ hn).2,rfl,e.2,(t.2 _ hi).2,h⟩⟩

end IU1796.History
