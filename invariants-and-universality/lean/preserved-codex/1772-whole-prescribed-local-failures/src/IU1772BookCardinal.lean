import IU1772UniformityProduct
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

structure Capacity (M n t e : ZFSet.{u}) : Prop where
  lower : Algebra.Arithmetic M n t
  upper : Algebra.Arithmetic M t e
  sq : Below M (prod e e) e

theorem capacity (W : Space M) (h : Hyp M D L)
    (hi : i ∈ D) (dn : D ∈ n) (rn : Regular M n)
    (nt : Next M n t) (te : Next M t e)
    (hn : Indexed M n) (ht : Indexed M t) (he : Indexed M e) : Capacity M n t e := by
  have rt := successor_regular W h hn rn dn hi ht nt
  have dt := rt.1.1.1 _ nt.1 _ dn
  have re := successor_regular W h ht rt dt hi he te
  have de := re.1.1.1 _ te.1 _ dt
  exact ⟨⟨hn,rn,⟨D,dn,i,hi⟩,square W h hn rn dn hi,ht.1,rt,nt.1,
    fun _ l => previous W ht.1 nt l⟩,⟨ht,rt,⟨n,nt.1,D,dn⟩,square W h ht rt dt hi,he.1,re,te.1,
    fun _ l => previous W he.1 te l⟩,square W h he re de hi⟩

def Fits (M e a : ZFSet.{u}) := a ∈ M ∧ Below M a e

theorem Fits.sub (h : Fits M e a) (W : Space M) (em : e ∈ M)
    (bm : b ∈ M) (s : b ⊆ a) : Fits M e b :=
  ⟨bm,restrict_below W bm h.1 em s h.2⟩

theorem Fits.prod (h : Fits M e a) (W : Space M) (em : e ∈ M)
    (sq : Below M (ZFSet.prod e e) e) (k : Fits M e b) : Fits M e (ZFSet.prod a b) :=
  ⟨W.prod h.1 k.1,compose_injections W (W.prod h.1 k.1) (W.prod em em) em
    (times W h.1 em k.1 em h.2 k.2) sq⟩

theorem Capacity.index (c : Capacity M n t e) (W : Space M) : Indexed M e :=
  high_index W c.upper.tm c.upper.rt c.upper.nt c.lower.nt

theorem Capacity.top (c : Capacity M n t e) (W : Space M) : Fits M e e :=
  ⟨c.upper.tm,identity_below W c.upper.tm (fun _ k => k)⟩

theorem Capacity.mid (c : Capacity M n t e) (W : Space M) : Fits M e t :=
  (c.top W).sub W c.upper.tm c.lower.tm (c.upper.rt.1.1.1 _ c.upper.nt)

theorem Capacity.join (c : Capacity M n t e) (W : Space M) (p : Fits M e a) (q : Fits M e b) :
    Fits M e (prod a b) := p.prod W c.upper.tm c.sq q

theorem Capacity.short (c : Capacity M n t e) (W : Space M) (H : Hyp M D L)
    (dn : D ∈ n) (hi : i ∈ D) (p : Fits M e a) : Fits M e (Short M e a) :=
  ⟨short_mem W c.upper.tm p.1,short_count W H (c.index W) c.upper.rt
    (c.upper.rt.1.1.1 _ c.upper.nt _ (c.lower.rt.1.1.1 _ c.lower.nt _ dn)) hi p.1 p.2⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Book
end
