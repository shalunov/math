import OrdinaryPlay824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

open Bad
variable (j : Inner N M) {W S s H : N.obj}

theorem words_up (g : words N H) : words M (j.i H) := by
  intro t
  constructor
  · intro m
    obtain ⟨x,u,rfl⟩ := j.unpack m
    obtain ⟨n,a⟩ := (g x).mp u
    refine ⟨up j n,?_⟩
    rw [← j.two]
    exact (j.map_iff ..).mpr a
  · rintro ⟨n,a⟩
    obtain ⟨k,rfl⟩ := onto j n
    rw [← j.two] at a
    obtain ⟨x,rfl⟩ := j.finite_graph (up j k).property a
    exact (j.mem ..).mpr ((g x).mpr ⟨k,(j.map_iff ..).mp a⟩)

theorem strategy_up (m : strategy N S) : strategy M (j.i S) := by
  obtain ⟨H,g,v⟩ := m
  exact ⟨_,words_up j g,j.two ▸ (j.map_iff ..).mpr v⟩

theorem describes_up (w : works N W) (rs : real N s) (m : strategy N S)
    (a : describes j.inside W s S) : describes j.outside (j.i W) (j.i s) (j.i S) := by
  intro t i g
  obtain ⟨H,u,b⟩ := m
  have v : M.mem t (j.i H) := (words_up j u t).mpr
    (by obtain ⟨n,k,e,_⟩ := g; exact ⟨n,e⟩)
  obtain ⟨x,c,rfl⟩ := j.unpack v
  obtain ⟨k,y⟩ := key_total j.inside w u x c
  have z : key j.outside (j.i W) (j.i x) (up j k) := by
    obtain ⟨n,l,m,r,rfl⟩ := y
    obtain ⟨d,q⟩ := word_history j.outside (n := up j n) (upward j w)
      (show M.Map (j.i x) (up j n).val M.two from j.two ▸ (j.map_iff ..).mpr m)
    obtain ⟨d',rfl⟩ := onto j d
    have old : hist N W x n.val d'.val := by
      have r' : ∀ t, Run.pattern M (j.i W) (j.i n.val) (j.i t) (j.i x) ↔
          Run.pattern N W n.val t x := by
        intro t
        constructor
        · intro u i v
          have e := u (j.i i) ((j.mem ..).mpr v)
          rw [j.at_pair,j.app m v,← j.one,j.eq_iff] at e
          exact e
        · intro u i v
          obtain ⟨i,d,rfl⟩ := j.unpack v
          rw [j.at_pair,j.app m d,← j.one,j.eq_iff]
          exact u i d
      exact ⟨(r' _).mp q.1,fun t e o => q.2 _ ((j.mem ..).mpr e) ((r' _).mpr o)⟩
    obtain rfl := hist_unique j.inside (n := n) (k := l) (l := d') r old
    refine ⟨up j n,up j l,j.two ▸ (j.map_iff ..).mpr m,q,?_⟩
    rw [slot,slot,(starts j).2.1,Bad.address,Bad.address]
  rw [key_single j.outside g z,j.app b c,a x k y]
  exact (j.app rs k.property).symm
end Brief824.Game
