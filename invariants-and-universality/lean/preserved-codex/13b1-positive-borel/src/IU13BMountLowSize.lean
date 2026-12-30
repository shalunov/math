import IU13BMountFullStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace Capacity
open Calculus
variable {b c f h k m v' a' s' t' i' j' : M.obj}

variable {β θ : M.obj}

theorem low_rank (p : Local M Y) (b : Bounds M Y) (ky : M.mem κ Y) (ey : M.mem E Y)
    (c : RegularCut M Y β J C) (w : M.mem M.omega β)
    (r : RegularCut M Y θ H L) (kl : M.sub κ L)
    (tb : M.mem θ β) (rb : M.mem ρ β)
    (v : LowTerms M Y κ L ρ E V) : M.mem V C := by
  have y := c.relative_local p w
  have ry := p.trans _ c.hist.height _ rb
  obtain ⟨W,wy,u⟩ := p.bounded_chart b ky r.inner ry ey kl
  have vy : M.mem V Y := (M.laws.ext W V fun x => (u x).trans (v x).symm) ▸ wy
  obtain ⟨D,hd⟩ := c.hist.exists_at (below_top tb)
  have lc : M.mem L C := c.downward r.inner (c.hist.below (at_top _ _) c.top tb hd).1
    (fun _ xl => r.hist.common (c.hist.lower tb) r.top hd _ xl (p.trans _ r.inner _ xl))
  obtain ⟨I,ic,g⟩ := y.square lc
  obtain ⟨U,uc,h⟩ := y.internal_power ic
  obtain ⟨B,bc,a,t⟩ := c.hist.bounds c.top c.lim _ (y.pair uc (c.ordinals _ rb))
  have ub := t _ a U ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  have ab := t _ a ρ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨Z,zc,q⟩ := y.square bc
  apply c.downward vy zc
  intro z zv
  obtain ⟨f,i,d,A,fy,ir,m,_,_,rfl⟩ := (v _).mp zv
  have sub : M.sub f I := by
    intro x xf
    obtain ⟨j,jd,rfl⟩ := m.2.map.1 _ xf
    exact (g _).mpr ⟨_,_,kl _ (m.1 _ jd),(m.2.map.2 _ jd).1,rfl⟩
  have fu := (h _).mpr ⟨c.downward fy ic sub,sub⟩
  exact (q _).mpr ⟨_,_,t _ ub _ fu,t _ ab _ ir,rfl⟩

theorem small_at (p : Local M Y) (b : Bounds M Y)
    (c : RegularCut M Y β J C) (w : M.mem M.omega β)
    (v : Limit M Y β) (vc : M.mem V C) : NoCofinalMap M Y V β := by
  obtain ⟨i,ib,H,hi,vh⟩ := c.earlier vc
  have vy := p.trans _ c.inner _ vc
  have hy := edge_mem p.trans c.hist.book hi
  obtain ⟨f,fy,m,e⟩ := p.choice (fun _ _ x y => y = x) (equal M 5 4)
    _ vy _ hy _ vy (fun x h => ⟨x,vh _ h,rfl⟩)
  have inj : M.InjOn f V := fun _ _ a d g => ((e _ a).symm.trans g).trans (e _ d)
  obtain ⟨d,g,db,gy,mg,j⟩ := Fits.pull p c.hist.height vy hy fy m inj (below p b v c.hist ib hi)
  intro l ly ml bad
  obtain ⟨a,av,_⟩ := bad _ w
  obtain ⟨s,sy,ms,o⟩ := reverse p vy (p.trans _ c.hist.height _ db) gy mg j av
  exact (v.regular _ db).quotient p (p.trans _ c.hist.height _ db) vy c.hist.height sy ms o l ly ml bad
end Capacity
end IU13B1.Neeman
