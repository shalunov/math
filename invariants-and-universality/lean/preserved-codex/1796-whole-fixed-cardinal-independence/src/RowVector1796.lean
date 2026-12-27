import AxisScan1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {G H : GroupCode M} {W a F T U P n r b X : M.obj}

structure VectorAt (M : ZFCModel.{0}) (e a n k r x : M.obj) : Prop where
  on : ∀ i, M.mem i n → M.app x (site M n (M.app r i) k) = a
  support : ∀ m v j, M.mem m M.omega → M.mem v M.K → M.mem j M.omega →
    M.app x (site M m v j) ≠ e → n = m ∧ k = j ∧ ∃ i, M.atPair r i v

theorem vector_table (p : BasisGroup G H W a F) (l : Blocks M T U P W)
    (hn : M.mem n M.omega) :
    ∃ X, M.Map X P H.carrier ∧ ∀ r b, M.atPair (M.app T n) r b →
      ∀ k, M.mem k M.omega → ∃ h x, M.Map h n H.carrier ∧ WordValue H h n x ∧
        (∀ i, M.mem i n → M.app h i = joinVal M X (M.app r i) k) ∧
        VectorAt M G.id a n k r x := by
  obtain ⟨R,w⟩ := M.relate P H.carrier (push n (M.env F))
    (fun s => ∃ j, j = M.ordered (s 2) (s 0) ∧ M.atPair (s 3) j (s 1)) (by sets16410)
  change M.Rel P H.carrier R (fun i x => ∃ j, j = M.ordered n i ∧ M.atPair F j x) at w
  obtain ⟨X,m,d⟩ := ZFCModel.select w (fun _ hi =>
    let u := p.axes.2 _ (prod_hit l.sites hn hi)
    ⟨_,u.1,_,rfl,u.2⟩)
  refine ⟨_,m,?_⟩
  intro r b rb k hk
  obtain ⟨mr,jr⟩ := ((l.ranks _ hn).2.1.row rb).1
  obtain ⟨R,w⟩ := M.relate n W (push r (push k (M.env n)))
    (fun s => ∃ v z, M.atPair (s 2) (s 0) v ∧ z = M.ordered v (s 3) ∧ s 1 = M.ordered (s 4) z)
    (by sets16410)
  change M.Rel n W R (fun i w => ∃ v z, M.atPair r i v ∧ z = M.ordered v k ∧ w = M.ordered n z) at w
  obtain ⟨q,mq,f⟩ := ZFCModel.select w (fun _ hi =>
    ⟨_,l.hit hn (mr.2 _ hi).1 hk,_,_,(mr.2 _ hi).2,rfl,rfl⟩)
  have row (i) (hi : M.mem i n) : M.app q i = site M n (M.app r i) k := by
    obtain ⟨v,_,h,rfl,z⟩ := f i hi
    rw [map_at mr h]
    exact z
  have inj : M.InjOn q n := by
    intro i j hi hj eq
    rw [row _ hi,row _ hj] at eq
    exact jr _ _ hi hj (ordered_inj (ordered_inj eq).2).1
  obtain ⟨h,mh,t⟩ := precompose mq p.axes
  obtain ⟨x,u,_⟩ := word_value_unique H hn mh
  refine ⟨h,x,mh,u,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,rfl,v⟩ := d _ (prod_hit l.probes (mr.2 _ hi).1 hk)
    rw [t _ hi,row _ hi]
    exact map_at p.axes v
  · intro i hi
    have mem := l.hit hn (mr.2 _ hi).1 hk
    exact (basis_value p hn mq inj mh t u mem).1 ⟨_,hi,row _ hi ▸ (mq.2 _ hi).2⟩
  intro m v j hm hv hj ne
  have yes : Passed M n q (site M m v j) :=
    byContradiction fun no => ne ((basis_value p hn mq inj mh t u (l.hit hm hv hj)).2 no)
  obtain ⟨i,hi,s⟩ := yes
  obtain ⟨eq,e⟩ := ordered_inj ((row i hi).symm.trans (map_at mq s))
  obtain ⟨ev,ek⟩ := ordered_inj e
  exact ⟨eq,ek,i,ev ▸ (mr.2 _ hi).2⟩

end IU1796.Lower
