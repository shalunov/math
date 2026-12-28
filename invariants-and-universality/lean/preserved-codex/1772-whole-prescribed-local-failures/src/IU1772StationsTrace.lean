import IU1772StationsRule
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Stations
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem marker (W : Space N) (h : Arithmetic N n t)
    (ym : Y ∈ N) (b : Below N Y n)
    (closed : ∀ x ∈ t, x ∈ Y → x ⊆ Y) : ∃ z ∈ t, Face t Y z := by
  obtain ⟨D,d,_⟩ := h.room
  have ht := high_index W h.tm h.rt h.nt d
  have m := inter_mem W ym h.tm
  have s := small_sub W h.tm ⟨n,h.nt,h.reg.1.1,b⟩ m (fun _ k => (mem_inter.mp k).1)
  obtain ⟨j,jt,c⟩ := small_bound W ht h.rt m (fun _ k => (mem_inter.mp k).2) s
  have ne : ∃ x ∈ t, x ∉ Y := ⟨j,jt,fun q => mem_irrefl _ (c (mem_inter.mpr ⟨q,jt⟩))⟩
  obtain ⟨z,⟨zt,k,l⟩,_⟩ := h.rt.1.1.least ne
  refine ⟨z,zt,fun x xt => ⟨fun p => not_not.mp (l _ p),?_⟩⟩
  intro p
  rcases h.rt.1.1.2.2 x xt z zt with e|e|e
  · exact e
  · exact (k (e ▸ p)).elim
  exact (k (closed _ xt p e)).elim

theorem past_marker (W : Space N) (h : Arithmetic N n t) (im : i ∈ N) (um : U ∈ N)
    (fm : f ∈ N) (b : Below N (past U i f) n)
    (l : Governed i U f (Station N n t U R X T j)) :
    ∃ z ∈ t, Face t (past U i f) z := by
  apply marker W h (past_mem W um im fm) b
  intro x xt p y yx
  obtain ⟨_,k,ki,a,au,ka,xa⟩ := mem_sep.mp p
  obtain ⟨s,_,_,_,z,zt,u,_⟩ := l.2 _ ki _ ka
  have yz := h.rt.1.1.2.1 _ zt _ ((u x xt).mpr xa) _ yx
  have ya := (u y (h.rt.1.1.1 _ xt _ yx)).mp yz
  exact mem_sep.mpr ⟨s ya,k,ki,a,au,ka,ya⟩

theorem trace_le (ot : OrdinalSet t) (m : Face t (past U i f) z) (zt : z ∈ t)
    (ki : k ∈ i) (au : a ∈ U) (p : pair k a ∈ f) (s : a ⊆ U)
    (xt : x ∈ t) (l : Face t a x) : x ∈ z ∨ x = z := by
  rcases ot.2.2 _ xt _ zt with e|e|e
  · exact .inl e
  · exact .inr e
  have za := (l _ zt).mp e
  exact (mem_irrefl _ ((m _ zt).mpr (mem_sep.mpr ⟨s za,k,ki,a,au,p,za⟩))).elim

end MixedBV.Ground.Relative.Native.Signed.Fusion.Stations
end
