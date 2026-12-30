import IU13BMountConstant
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q κ Λ E F H T R P G D f g x y a b A : M.obj}
namespace Plane
variable (p : Plane M Q κ Λ E F H T R P G)
include p

theorem fixed_step (al : M.mem a Λ) {z : M.obj}
    (u : FixedImage M Q κ G a x y) (v : FixedImage M Q κ G a (M.succ x) z) :
    z = M.succ y := by
  obtain ⟨f,fq,m,c,_,rfl,l⟩ := u
  obtain ⟨g,gq,n,d,_,rfl,r⟩ := v
  rw [←map_at p.map l,←map_at p.map r]
  apply M.laws.ext
  intro w
  rw [M.mem_succ]
  by_cases wp : M.mem w P
  · obtain ⟨t,b,e,rfl⟩ := p.term wp
    have k := triple_in e.2.1 al al
    have j := p.total fq m al
    have h := p.cube.meet k (p.atomic k 0 1 e j false) (p.atomic k 0 1 e j true)
    obtain ⟨s,ks,hg,hf,he⟩ := p.cube.realize
      (p.cube.meet k (p.atomic k 0 1 e (p.total gq n al) false) h) k
    refine hg.trans (Iff.trans ?_ (or_congr hf.symm he.symm))
    change M.mem (M.app t (s 0)) (M.app g (s 1)) ↔
      M.mem (M.app t (s 0)) (M.app f (s 1)) ∨ M.app t (s 0) = M.app f (s 1)
    rw [map_at n (d _ (ks 1)),map_at m (c _ (ks 1)),M.mem_succ]
  have fP := p.at_term (p.total fq m al)
  have gP := p.at_term (p.total gq n al)
  exact ⟨fun u => (wp (p.trans _ gP _ u)).elim,
    fun u => u.elim (fun m => (wp (p.trans _ fP _ m)).elim) (fun t => (wp (t.symm ▸ fP)).elim)⟩

theorem fixed_omega (al : M.mem a Λ) : ∀ i, M.mem i M.omega →
    ∀ y, FixedImage M Q κ G a i y → y = i := by
  refine M.induct (push Q (push κ (push G (M.env a))))
    (fun s => ∀ y, FixedImage M (s 1) (s 2) (s 3) (s 4) (s 0) y → y = s 0)
    (by unfold FixedImage; sets16410) ?_ ?_
  · intro y vy
    apply M.laws.ext
    intro z
    constructor
    · intro zy
      obtain ⟨g,b,d,A,_,bl,_,_,m,ad,ba,_,x⟩ :=
        p.from_fixed (p.loc.trans _ p.loc.nat _ M.laws.infinity.1.1) vy zy
      have w := triple_in bl bl bl
      obtain ⟨s,ks,u⟩ := p.cube.realize (p.cube.sign w (p.cube.unary _ _ ad 0)) w
      exact (M.laws.empty_spec _ (x _ (u.mp ba))).elim
    exact fun h => (M.laws.empty_spec _ h).elim
  intro i iw ih y z
  obtain ⟨q,_,t⟩ := p.constant_image (p.loc.trans _ p.loc.nat _ iw) al
  exact (p.fixed_step al t z).trans (congrArg M.succ (ih q t))

end Plane
end IU13B1.Neeman
