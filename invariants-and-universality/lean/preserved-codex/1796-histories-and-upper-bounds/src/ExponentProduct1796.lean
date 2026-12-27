import PowerProductBound1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R T U p f g P x y : M.obj} {a b c r s t h i w : Radius M}

theorem Exponent.common_bracket (e : Exponent M Q R T U p f P) (hx : M.mem (frac b) p)
    (hy : M.mem (frac c) p) (u : ¬M.mem (frac r) p) (v : ¬M.mem (frac s) p) :
    ∃ i j, M.mem (frac i) p ∧ ¬M.mem (frac j) p ∧
      ∀ z l, (RootTest M U z b l ∧ RootTest M U z r l) ∨
        (RootTest M U z c l ∧ RootTest M U z s l) →
        RootTest M U z i l ∧ RootTest M U z j l := by
  have m : Tables M Q T U := ⟨e.fractions,e.rows⟩
  have hi : ∃ i, M.mem (frac i) p ∧ i.le b ∧ i.le c := by
    rcases radius_le_total b c with l|l
    · exact ⟨b,hx,radius_self _,l⟩
    · exact ⟨c,hy,l,radius_self _⟩
  have lo : ∃ j, ¬M.mem (frac j) p ∧ r.le j ∧ s.le j := by
    rcases radius_le_total r s with l|l
    · exact ⟨s,v,l,radius_self _⟩
    · exact ⟨r,u,radius_self _,l⟩
  obtain ⟨i,mi,ib,ic⟩ := hi
  obtain ⟨j,nj,rj,sj⟩ := lo
  have ji := (radius_le_total j i).resolve_right
    (fun d => nj (((e.line _).mp e.cut).upper _ _ d mi))
  refine ⟨i,j,mi,nj,fun z l a' => ?_⟩
  rcases a' with ⟨b',r'⟩|⟨c',s'⟩
  · exact ⟨m.shrink_bracket ib (le_radius rj ji) b' r',m.shrink_bracket (le_radius ji ib) rj b' r'⟩
  exact ⟨m.shrink_bracket ic (le_radius sj ji) c' s',m.shrink_bracket (le_radius ji ic) sj c' s'⟩

theorem Exponent.mul (e : Exponent M Q R T U p f P) (bop : RealOp M Q R g Times)
    (hx : M.mem x R) (hy : M.mem y R) :
    M.app P (joinVal M g x y) = joinVal M g (M.app P x) (M.app P y) := by
  have m : Tables M Q T U := ⟨e.fractions,e.rows⟩
  refine M.laws.ext _ _ (fun i => ⟨e.times_lower bop hx hy _,?_⟩)
  intro hi
  have tx := (e.map.2 _ hx).1
  have ty := (e.map.2 _ hy).1
  obtain ⟨r,rfl⟩ := (e.fractions _).mp (((e.line _).mp (bop.closed tx ty)).sub _ hi)
  obtain ⟨α,β,γ,a1,a2,q,k⟩ := (bop.2.2 _ _ tx ty r).mp hi
  obtain ⟨sx,kx,x1,b,d,mx,hb,nd,p1,p2⟩ := (e.upper _ hx _).mp a1
  obtain ⟨sy,ky,y1,c,j,my,hc,nj,p3,p4⟩ := (e.upper _ hy _).mp a2
  obtain ⟨u,v,hu,nv,adj⟩ := e.common_bracket hb hc nd nj
  obtain ⟨l1,l2⟩ := adj _ _ (.inl ⟨p1,p2⟩)
  obtain ⟨l3,l4⟩ := adj _ _ (.inr ⟨p3,p4⟩)
  obtain ⟨z,w'⟩ := times_exists x1 y1
  obtain ⟨t,o⟩ := times_exists sx sy
  exact (e.upper _ (bop.closed hx hy) r).mpr
    ⟨t,k.left (o.monotone q kx.1 ky.1),z,u,v,bop.times_at e.line hx hy mx my w',hu,nv,
      m.root_mul l1 l3 w' o,m.root_mul l2 l4 w' o⟩

end IU1796.History
