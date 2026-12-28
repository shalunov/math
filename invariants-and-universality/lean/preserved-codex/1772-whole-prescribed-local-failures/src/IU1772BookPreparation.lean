import IU1772BookCardinal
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

def tierPool (M t e : ZFSet.{u}) := prod (Short M e e) (Short M e (prod e t))

theorem tier_in (W : Space M) (c : Capacity M n t e) (am : a ∈ M) (fm : f ∈ M)
    (s : a ⊆ e) (u : f ⊆ prod a t) (b : Below M a t) :
    pair a f ∈ tierPool M t e := by
  have mid := c.lower.tm
  have l := W.prod am mid
  have z := compose_injections W l (W.prod mid mid) mid
    (times W am mid mid mid b (identity_below W mid (fun _ k => k))) c.upper.sq
  have m := restrict_below W fm l mid u z
  have sub : f ⊆ prod e t := by
    intro x h
    obtain ⟨j,p,y,q,rfl⟩ := mem_prod.mp (u h)
    exact pair_mem_prod.mpr ⟨s p,q⟩
  exact pair_mem_prod.mpr ⟨short_iff.mpr ⟨s,am,t,c.upper.nt,c.upper.reg.1.1,b⟩,
    short_iff.mpr ⟨sub,fm,t,c.upper.nt,c.upper.reg.1.1,m⟩⟩

theorem fits_tier (W : Space M) (H : Hyp M D L)
    (dn : D ∈ n) (hi : i ∈ D) (c : Capacity M n t e) : Fits M e (tierPool M t e) :=
  c.join W (c.short W H dn hi (c.top W)) (c.short W H dn hi (c.join W (c.top W) (c.mid W)))

theorem fits_preparation (d₀ : Data M D L V T E J X Y)
    (hi : i ∈ D) (lbl : Labels L V T E i n t e) (H : Hyp M D L) (c : Capacity M n t e) :
    Fits M e (d₀.bank.site hi).carrier := by
  have W := d₀.space
  have dn := (d₀.true_labels hi lbl).1
  have b := fits_tier W H dn hi c
  refine (c.join W b b).sub W c.upper.tm (d₀.bank.site hi).carrier_mem ?_
  intro z h
  obtain ⟨a,am,f,fm,b,bm,g,gm,rfl,l,k,_⟩ := (d₀.site_iff hi lbl).mp h
  have bound {x r} (xm : x ∈ M) (s : SmallIn M r x) (le : r ⊆ t) : Below M x t := by
    obtain ⟨v,m,_,p⟩ := s
    have tm := c.lower.tm
    have v' := W.down tm (le m)
    exact compose_injections W xm v' tm p (identity_below W v' (c.lower.rt.1.1.1 _ (le m)))
  exact pair_mem_prod.mpr ⟨tier_in W c am fm l.1 l.2.1 (bound am l.2.2.1 (fun _ m => m)),
    tier_in W c bm gm k.1 k.2.1 (bound bm k.2.2.1 (c.lower.rt.1.1.1 _ c.lower.nt))⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Book
end
