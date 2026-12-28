import IU1772BookPreparation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Book
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem fits_short (W : Space M) (H : Hyp M D L) (dn : D ∈ n)
    (hi : i ∈ D) (c : Capacity M n t e) (a : Fits M e A) : Fits M e (Short M n A) := by
  refine (c.short W H dn hi a).sub W c.upper.tm (short_mem W c.lower.idx.1 a.1) ?_
  intro x h
  obtain ⟨s,m,i,l,b⟩ := short_iff.mp h
  exact short_iff.mpr ⟨s,m,i,c.upper.rt.1.1.1 _ c.upper.nt _ (c.lower.rt.1.1.1 _ c.lower.nt _ l),b⟩

theorem fits_first (W : Space M) (H : Hyp M D L) (dn : D ∈ n)
    (hi : i ∈ D) (c : Capacity M n t e) (p : Pow M (prod t t) Y) :
    Fits M e (first M n t Y) := by
  have m := c.mid W
  have a := fits_short W H dn hi c m
  have l := c.short W H dn hi (c.join W m m)
  refine (c.join W a l).sub W c.upper.tm (first_mem W c.lower.idx.1 c.lower.tm p) ?_
  intro z h
  obtain ⟨x,v,f,k,rfl,_⟩ := mem_pairSep.mp h
  obtain ⟨fm,s⟩ := (p.2 _).mp k
  have tm := c.lower.tm
  exact pair_mem_prod.mpr ⟨v,short_iff.mpr ⟨s,fm,t,c.upper.nt,c.upper.reg.1.1,
    restrict_below W fm (W.prod tm tm) tm s c.upper.sq⟩⟩

theorem fits_raw (W : Space M) (H : Hyp M D L) (dn : D ∈ n)
    (hi : i ∈ D) (c : Capacity M n t e) (p : Fits M e C) :
    Fits M e (raw M C n t e) := by
  have b := c.mid W
  have l : Fits M e (insert t t) :=
    (c.top W).sub W c.upper.tm (insert_mem W b.1 b.1)
      (fun _ k => (mem_insert_iff.mp k).elim (fun q => q.symm ▸ c.upper.nt)
        (fun q => c.upper.rt.1.1.1 _ c.upper.nt _ q))
  exact c.join W p (fits_short W H dn hi c (c.join W (c.top W) (c.join W l b)))

end MixedBV.Ground.Relative.Native.Signed.Fusion.Book
end
