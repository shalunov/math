import IU1772BookRaw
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

theorem matrix_small (W : Space M) (H : Hyp M D L) (c : Capacity M n t e)
    (u : Fits M e U) (k : K ∈ books M U t) : Below M K t := by
  obtain ⟨sub,m,b⟩ := books_iff.mp k
  have tm := c.upper.idx.1
  have d := Indexed.product W H c.upper.idx c.upper.idx
  have im := indexed_below W (c.index W) u.1 u.2
  have s := join_family W H d c.upper.idx im m (fun a h => (b a h).2)
  have a := collect_mem W u.1 d.1 m
  have p : Fits M t (prod t t) := ⟨d.1,c.upper.sq⟩
  have q : Fits M t (prod (prod t t) t) := p.prod W tm c.upper.sq
    ⟨tm,identity_below W tm (fun _ h => h)⟩
  have r : Fits M t (collect U (prod t t) K) := ⟨a,compose_injections W a q.1 tm s q.2⟩
  refine ((p.prod W tm c.upper.sq r).sub W tm m ?_).2
  intro z h
  obtain ⟨x,l,y,v,rfl⟩ := mem_prod.mp (sub h)
  exact pair_mem_prod.mpr ⟨l,collect_iff.mpr ⟨v,x,l,h⟩⟩

theorem fits_books (W : Space M) (H : Hyp M D L) (dn : D ∈ n) (hi : i ∈ D)
    (c : Capacity M n t e) (u : Fits M e U) : Fits M e (books M U t) := by
  have tt := c.join W (c.mid W) (c.mid W)
  refine (c.short W H dn hi (c.join W tt u)).sub W c.upper.tm (books_mem W u.1 c.lower.tm) ?_
  intro K k
  obtain ⟨s,m,_⟩ := books_iff.mp k
  exact short_iff.mpr ⟨s,m,t,c.upper.nt,c.upper.reg.1.1,matrix_small W H c u k⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Book
end
