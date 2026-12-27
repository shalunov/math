import FractionDivision1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R x : M.obj} {a b c r s t : Radius M}

theorem expand_axis {A B D L J P : M.obj} (h : M.Product A B L) (i : M.Product D B J)
    (p : M.Product A J P) {C : M.obj} (k : M.Product L D C) : M.Equinum C P := by
  obtain ⟨J',j⟩ := M.cartesian B D
  obtain ⟨T,v⟩ := M.cartesian A J'
  exact equinum_transitive (product_associate h j k v)
    (product_equinum v p (antisymm (M.refl_bound _) (M.refl_bound _))
      (antisymm (flip_product j i) (flip_product i j)))

/-- The upper and lower choices depend on the scalar and the two
    thresholds alone. They work for every argument of multiplication. -/
theorem uniform_product (q : Fractions M Q) (u : UpperCut M Q x) (pos : x ≠ Q)
    (h : Strict a b) : ∃ l v i j, ¬M.mem (frac l) x ∧ M.mem (frac v) x ∧
      Times (reciprocal l) a i ∧ Times (reciprocal v) b j ∧ i.le j := by
  obtain ⟨A,B,p,r,w⟩ := strict_iff.mp h
  have fa := finite_radius_product a.numNat b.denNat p
  have fb := finite_radius_product b.numNat a.denNat r
  obtain ⟨n,hn,e⟩ := fa
  obtain ⟨o,ho⟩ := product_point p a.numPos b.denPos
  have ne : n ≠ M.empty := by
    obtain ⟨f,m,_⟩ := e
    exact nonempty_set (m.2 _ ho).1
  obtain ⟨z,d,hz,hd,nz,nd,sub,l0,v0⟩ := grid_crossing q u pos hn ne
  let l : Radius M := ⟨z,d,hz,hd,nz,nd⟩
  let v : Radius M := ⟨M.succ z,d,M.laws.infinity.1.2 _ hz,hd,M.succ_ne z,nd⟩
  obtain ⟨i,k⟩ := times_exists (reciprocal l) a
  obtain ⟨j,y⟩ := times_exists (reciprocal v) b
  refine ⟨l,v,i,j,l0,v0,k,y,?_⟩
  obtain ⟨J,t⟩ := M.cartesian d (M.succ z)
  obtain ⟨K,f⟩ := M.cartesian d z
  obtain ⟨P,m⟩ := M.cartesian A J
  obtain ⟨S,s⟩ := M.cartesian B K
  obtain ⟨U,g⟩ := M.cartesian i.num j.den
  obtain ⟨V,c⟩ := M.cartesian j.num i.den
  obtain ⟨L,a'⟩ := M.cartesian A (M.succ z)
  obtain ⟨H,b'⟩ := M.cartesian B z
  obtain ⟨C,p'⟩ := M.cartesian L d
  obtain ⟨D,q'⟩ := M.cartesian H d
  have step := grid_ratio (finite_radius_product a.numNat b.denNat p) fb hz w
    (ZFCModel.trans (small_of_equinum e) (sub_bound sub)) a' b'
  have left := equinum_transitive (expand_axis a' t m p') (product_cross k.swap y.swap p t m g)
  have right := equinum_transitive (expand_axis b' f s q') (product_cross y.swap k.swap r f s c)
  exact ⟨U,V,g,c,ZFCModel.trans (sym_bound left)
    (ZFCModel.trans (product_atMost p' q' step (M.refl_bound _)) (small_of_equinum right))⟩

theorem scalar_window (q : Fractions M Q) (u : UpperCut M Q x) (pos : x ≠ Q)
    (h : Strict a b) : ∃ l v i j s, ¬M.mem (frac l) x ∧ M.mem (frac v) x ∧
      Times (reciprocal l) a i ∧ Strict i j ∧ Times v j s ∧ Strict s b := by
  obtain ⟨r,h1,h2⟩ := h.between
  obtain ⟨t,l',w⟩ := h2.between
  obtain ⟨l,v,d,j,lo,hi,p,k,m⟩ := uniform_product q u pos l'
  obtain ⟨i,e⟩ := times_exists (reciprocal l) a
  obtain ⟨s,z⟩ := times_exists v j
  exact ⟨l,v,i,j,s,lo,hi,e,(e.increasing p h1).right m,z,w.left (Times.cancel k z)⟩

end IU1796.History
