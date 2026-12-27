import PowerBounds1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q T U : M.obj}

theorem joint_bound (a b : Radius M) :
    ∃ w, AtLeastOne w ∧ Strict a w ∧ Strict b w := by
  obtain ⟨d,f⟩ := radius_sum_exists a b
  obtain ⟨z,v⟩ := radius_sum_exists (unitRadius M) d
  obtain ⟨w,h⟩ := greater_fraction z
  have k := h.left (sum_lower (reverse_sum v))
  obtain ⟨A,B,l,r,s⟩ := le_radius (sum_lower v) h.1
  obtain ⟨C,p⟩ := M.cartesian M.one w.num
  exact ⟨w,ZFCModel.trans (sym_bound (singleton_product_cardinal l))
    (ZFCModel.trans s (ZFCModel.trans (flip_product r p) (small_of_equinum
      (singleton_product_cardinal p)))),k.left (sum_lower f),k.left (sum_lower (reverse_sum f))⟩

/-- a^(i/j) < w, compared by raising a to i and w to j. -/
def RootTest (M : ZFCModel.{0}) (U : M.obj) (a b w : Radius M) :=
  ∃ p r, raised M U a b.num = frac p ∧ raised M U w b.den = frac r ∧ Strict p r

def RootCode (M : ZFCModel.{0}) (U a b w : M.obj) :=
  ∃ i j f g l r, b = M.ordered i j ∧ M.atPair U a f ∧ M.atPair U w g ∧
    M.atPair f i l ∧ M.atPair g j r ∧ Ground.Below M l r ∧ ¬Ground.Below M r l

theorem dRoot (M : ZFCModel.{0}) (U a b w : Nat) :
    M.D (fun s => RootCode M (s U) (s a) (s b) (s w)) := by
  unfold RootCode
  repeat first | apply dBelow | apply D.orderedEq | apply D.atPair | apply D.neg |
    apply D.both | apply D.some

theorem root_iff (q : Fractions M Q) (p : RowPowers M Q T U) (a b w : Radius M) :
    RootCode M U (frac a) (frac b) (frac w) ↔ RootTest M U a b w := by
  obtain ⟨V,_,m⟩ := p.2.1
  have u := p.row q a
  have v := p.row q w
  constructor
  · rintro ⟨i,j,f,g,l,r,h,d,e,s,t,k,n⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj h
    rw [← map_at m d] at s
    rw [← map_at m e] at t
    obtain ⟨x,rfl⟩ := (q _).mp (pair_domain u s).2
    obtain ⟨y,rfl⟩ := (q _).mp (pair_domain v t).2
    exact ⟨x,y,map_at u s,map_at v t,below_iff.mp k,fun z => n (below_iff.mpr z)⟩
  · rintro ⟨x,y,d,e,k,n⟩
    unfold raised at d e
    exact ⟨_,_,_,_,_,_,rfl,(m.2 _ (q.has a)).2,(m.2 _ (q.has w)).2,
      d ▸ (u.2 _ b.numNat).2,e ▸ (v.2 _ b.denNat).2,below_iff.mpr k,fun z => n (below_iff.mp z)⟩

theorem common_root_bound (q : Fractions M Q) (p : RowPowers M Q T U)
    (a b c : Radius M) : ∃ w, RootTest M U a b w ∧ RootTest M U a c w := by
  obtain ⟨i,d⟩ := (q _).mp ((p.row q a).2 _ b.numNat).1
  obtain ⟨j,e⟩ := (q _).mp ((p.row q a).2 _ c.numNat).1
  obtain ⟨w,h,l,r⟩ := joint_bound i j
  obtain ⟨x,u,v⟩ := p.lower q w h _ b.denNat b.denPos
  obtain ⟨y,s,t⟩ := p.lower q w h _ c.denNat c.denPos
  exact ⟨w,⟨i,x,d.symm,u,l.right v⟩,⟨j,y,e.symm,s,r.right t⟩⟩

end IU1796.History
