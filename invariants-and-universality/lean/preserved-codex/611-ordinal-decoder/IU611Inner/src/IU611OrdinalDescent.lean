import IU611Winning

/-! The ordinal continuous pullback game clause descends along the
canonical inclusion, independently of the infinity-Borel clause. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M N : Sets.{u}} [zm : ZF M] [zn : ZF N]
variable (j : Inclusion N M)
variable {a b c d r f i x y t s : N.obj}

variable {j}

theorem Shared.ordinal (h : Shared j c) (ad : AD M) (o : OrdinalAD M) : OrdinalAD N := by
  obtain ⟨C,θ,hc,ht,k⟩ := o
  have eq := zm.ext C (j.up c) (fun x => (hc x).trans (h.same x).symm)
  subst C
  obtain ⟨t,hθ,rfl⟩ := h.theta ht
  refine ⟨c,t,h.cantor,hθ,?_⟩
  intro d hd p hp f hf out cont a sub
  have small := belowImage hθ hd
  have o' (u) (hu : M.mem u (j.up p)) : Baire M (M.app (j.up f) u) := by
    obtain ⟨x,hx,rfl⟩ := (j.members _ _).mp hu
    rw [j.evaluate hf hx,Baire,←j.omega]
    exact j.mapUp (out _ hx)
  have sub' (u) (hu : M.mem u (j.up a)) : Baire M u := by
    obtain ⟨x,hx,rfl⟩ := (j.members _ _).mp hu
    rw [Baire,←j.omega]
    exact j.mapUp (sub _ hx)
  have det := k _ (j.mem.mpr hd) _ (h.plays small hp) _ (j.graphUp hf) o'
    (h.continuous small hp hf out cont) _ sub'
  apply h.determined (h.ad ad) small _ det
  intro x hx
  rw [j.evaluate hf ((hp _).mpr hx),j.mem]

end IU611.L
