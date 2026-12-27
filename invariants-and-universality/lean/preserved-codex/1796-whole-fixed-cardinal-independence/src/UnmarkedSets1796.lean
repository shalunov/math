import ConstantTotals1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {T U P W B n q r b D i : M.obj} {s : ScalarSystem M} {o : Curve s} {c : AxisField s}

def BlocksOf (M : ZFCModel.{0}) (T U W B : M.obj) :=
  ∀ D, M.mem D B ↔ M.sub D W ∧
    ∃ n r b k, M.mem n M.omega ∧ M.atPair (M.app T n) r b ∧ M.mem k M.omega ∧
      ¬ M.mem k (M.app U b) ∧ ∀ i, M.mem i D → ∃ v, (∃ j, M.atPair r j v) ∧ i = site M n v k

theorem unmarked_sets (l : Blocks M T U P W) : ∃ B, BlocksOf M T U W B := by
  obtain ⟨B,h⟩ := M.cut (M.power W) (push M.omega (push T (M.env U)))
    (fun w => ∃ n r b k E A, M.mem n (w 1) ∧ M.atPair (w 2) n E ∧ M.atPair E r b ∧
      M.mem k (w 1) ∧ M.atPair (w 3) b A ∧ ¬ M.mem k A ∧
      ∀ i, M.mem i (w 0) → ∃ v j p, M.atPair r j v ∧ p = M.ordered v k ∧ i = M.ordered n p)
    (by sets16410)
  change ∀ D, M.mem D B ↔ M.mem D (M.power W) ∧
    ∃ n r b k E A, M.mem n M.omega ∧ M.atPair T n E ∧ M.atPair E r b ∧ M.mem k M.omega ∧
      M.atPair U b A ∧ ¬ M.mem k A ∧
      ∀ i, M.mem i D → ∃ v j p, M.atPair r j v ∧ p = M.ordered v k ∧ i = M.ordered n p at h
  refine ⟨B,?_⟩
  intro D
  rw [h,M.laws.power_spec]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨n,r,b,k,E,A,hn,a,t,g,w,m,e⟩
    obtain rfl := (l.ranks _ hn).2.2 _ a
    obtain rfl := map_at l.bits w
    refine ⟨n,r,b,k,hn,t,g,m,?_⟩
    intro i hi
    obtain ⟨v,j,_,s',rfl,h'⟩ := e i hi
    exact ⟨v,⟨j,s'⟩,h'⟩
  rintro ⟨n,r,b,k,hn,t,g,m,e⟩
  have rows := l.ranks _ hn
  refine ⟨n,r,b,k,_,_,hn,rows.1,t,g,(l.bits.2 _ (rows.2.1.row t).2).2,m,?_⟩
  intro i hi
  obtain ⟨v,⟨j,y⟩,h'⟩ := e i hi
  exact ⟨v,j,_,y,rfl,h'⟩

def SiteRow (M : ZFCModel.{0}) (W n r k q : M.obj) :=
  (M.Map q n W ∧ M.InjOn q n) ∧ ∀ i, M.mem i n → M.app q i = site M n (M.app r i) k

theorem site_row (l : Blocks M T U P W) (hn : M.mem n M.omega) (hk : M.mem k M.omega)
    (u : M.atPair (M.app T n) r b) : ∃ q, SiteRow M W n r k q := by
  obtain ⟨m,j⟩ := ((l.ranks _ hn).2.1.row u).1
  obtain ⟨R,w⟩ := M.relate n W (push r (push k (M.env n)))
    (fun s => ∃ v z, M.atPair (s 2) (s 0) v ∧ z = M.ordered v (s 3) ∧ s 1 = M.ordered (s 4) z)
    (by sets16410)
  change M.Rel n W R (fun i w => ∃ v z, M.atPair r i v ∧ z = M.ordered v k ∧ w = M.ordered n z) at w
  obtain ⟨q,mq,f⟩ := ZFCModel.select w (fun _ hi =>
    ⟨_,l.hit hn (m.2 _ hi).1 hk,_,_,(m.2 _ hi).2,rfl,rfl⟩)
  have row (i) (hi : M.mem i n) : M.app q i = site M n (M.app r i) k := by
    obtain ⟨v,_,h,rfl,z⟩ := f i hi
    rw [map_at m h]
    exact z
  refine ⟨q,⟨mq,?_⟩,row⟩
  intro i a hi ha eq
  rw [row _ hi,row _ ha] at eq
  exact j _ _ hi ha (ordered_inj (ordered_inj eq).2).1

end IU1796.Lower
