import CompleteCompression1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R S A f g w T U d σ p P B k' x V F : M.obj} (G : GroupCode M)

theorem above_two_iff (q : Fractions M Q) (y : UpperCut M Q B)
    (e : ∀ r, M.mem (frac r) B ↔ Strict (twoRadius M) r) (h : UpperCut M Q p) :
    AboveTwo M p ↔ M.sub p B ∧ p ≠ B := by
  constructor
  · rintro ⟨c,l,n⟩
    have z : ¬M.sub B p := fun a => n (a _ ((e _).mpr l))
    exact ⟨(cut_order q y h).resolve_right z,fun a => z (fun _ b => a.symm ▸ b)⟩
  · rintro ⟨s,t⟩
    apply Classical.byContradiction
    intro k
    refine t (M.laws.ext _ _ (fun a => ⟨s _,?_⟩))
    intro ha
    obtain ⟨r,rfl⟩ := (q _).mp (y.sub _ ha)
    exact Classical.byContradiction (fun n => k ⟨r,(e _).mp ha,n⟩)

/-- Strict upper tests on powered limits transfer to a single large
    set of coordinates. This implication alone gives no reverse bound. -/
theorem Exponent.high (z : Exponent M Q R T U p f P) (u : MaxFIP M X V)
    (m : M.Map F X R) (h : CutLimit M V F x) (hx : M.mem x R)
    {r : Radius M} (v : M.mem (frac r) (M.app P x)) :
    Large M V (fun i => M.mem (frac r) (M.app P (M.app F i))) := by
  obtain ⟨a,l,s,t,c,hs,ht,hc,b,j⟩ := (z.upper _ hx _).mp v
  obtain ⟨D,k,w'⟩ := h.high u z.line m hs
  exact ⟨D,k,fun i hi => (z.upper _ (m.2 _ (u.sub k _ hi)).1 _).mpr
    ⟨a,l,s,t,c,w' _ hi,ht,hc,b,j⟩⟩

theorem Exponent.high_sum (z : Exponent M Q R T U p f P) (u : MaxFIP M X V)
    (m : M.Map F X R) (h : CutLimit M V F x) (hx : M.mem x R)
    {y H : M.obj} (n : M.Map H X R) (k : CutLimit M V H y) (hy : M.mem y R)
    {r : Radius M} (v : M.mem (frac r) (pSum M f P x y)) :
    Large M V (fun i => M.mem (frac r) (pSum M f P (M.app F i) (M.app H i))) := by
  obtain ⟨a,b,c,s,t,l,j⟩ := (z.add.2.2 _ _ (z.map.2 _ hx).1 (z.map.2 _ hy).1 r).mp v
  obtain ⟨D,d,e⟩ := (z.high u m h hx s).both (z.high u n k hy t) u
  refine ⟨D,d,?_⟩
  intro i hi
  have v' := u.sub d _ hi
  exact (z.add.2.2 _ _ (z.map.2 _ (m.2 _ v').1).1 (z.map.2 _ (n.2 _ v').1).1 r).mpr
    ⟨a,b,c,(e _ hi).1,(e _ hi).2,l,j⟩

theorem Exponent.midpoint (z : Exponent M Q R T U p f P)
    (h : NormSpace G Q R f g w σ d) {a y : M.obj}
    (ha : M.mem a R) (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    MidpointTest G d f P σ a x y ↔
      ClarksonProbe M U p (M.app d x) (M.app d y)
        (M.app d (joinVal M σ a (G.prod x y)))
        (M.app d (joinVal M σ a (G.prod x (G.inverse y)))) :=
  z.clarkson (h.norm.norm.2 _ hx).1 (h.norm.norm.2 _ hy).1
    (h.norm.norm.2 _ (h.action.mem G ha (product_mem G hx hy))).1
    (h.norm.norm.2 _ (h.action.mem G ha (product_mem G hx (inverse_mem G hy)))).1

end IU1796.History
