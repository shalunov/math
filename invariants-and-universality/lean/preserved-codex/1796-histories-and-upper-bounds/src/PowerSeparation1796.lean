import ZeroPower1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f T U p P x : M.obj} {a b c r : Radius M}

theorem Tables.root_base (t : Tables M Q T U) (m : a.le b) (h : RootTest M U b c r) :
    RootTest M U a c r := by
  obtain ⟨u,v,j,k,d⟩ := h
  obtain ⟨w,g⟩ := t.value a c.numNat
  exact ⟨w,v,g,k,d.left (t.compare m c.numNat g j)⟩

theorem Exponent.nonzero (e : Exponent M Q R T U p f P) (hx : M.mem x R)
    (z : M.app P x = Q) : x = Q := by
  have cut := (e.line _).mp hx
  have t : Tables M Q T U := ⟨e.fractions,e.rows⟩
  obtain ⟨B,hB⟩ := ((e.line _).mp e.cut).finite
  refine M.laws.ext _ _ (fun r => ⟨cut.sub _,?_⟩)
  intro hr
  obtain ⟨a,rfl⟩ := (e.fractions _).mp hr
  obtain ⟨v,m,g⟩ := meet_radius a (unitRadius M)
  obtain ⟨w,k⟩ := t.value v B.numNat
  obtain ⟨s,le,ls⟩ := meet_radius w (unitRadius M)
  obtain ⟨u,l⟩ := smaller_radius s
  have h : M.mem (frac u) (M.app P x) := z.symm ▸ e.fractions.has u
  obtain ⟨r,b,α,β,γ,hα,hβ,hγ,j,o⟩ := (e.upper _ hx u).mp h
  rcases radius_le_total α a with hy|hy
  · exact cut.upper _ _ hy hα
  have ne : γ.le B := (radius_le_total _ _).resolve_right
    (fun p' => hγ (((e.line _).mp e.cut).upper _ _ p' hB))
  have root : RootTest M U v B r := by
    rcases radius_le_total β B with v'|v'
    · exact (t.root_compare v').2 g (t.root_base (le_radius m hy) j)
    · exact t.root_base (le_radius m hy) (t.shrink_bracket v' ne j o)
  obtain ⟨W,y,k',q,z'⟩ := root
  have eq := same_radius (k'.symm.trans k)
  subst W
  have den : M.AtMost M.one B.den := by
    obtain ⟨A,i⟩ := M.cartesian M.one B.den
    exact ZFCModel.trans (into_right i B.denPos) (small_of_equinum (singleton_product_cardinal i))
  have lt := b.right l.1
  have left := (t.order (unitRadius M).numNat B.denNat den (t.first r) q).2 (le_radius lt.1 ls)
  exact (z'.2 (le_radius left (le_radius lt.1 le))).elim

theorem Exponent.monotone (e : Exponent M Q R T U p f P) {y}
    (hx : M.mem x R) (hy : M.mem y R) (h : M.sub y x) : M.sub (M.app P y) (M.app P x) := by
  intro i hi
  obtain ⟨r,rfl⟩ := (e.fractions _).mp (((e.line _).mp (e.map.2 _ hy).1).sub _ hi)
  obtain ⟨u,l,a,b,c,v,j,n,o,q⟩ := (e.upper _ hy r).mp hi
  exact (e.upper _ hx r).mpr ⟨u,l,a,b,c,h _ v,j,n,o,q⟩

end IU1796.History
