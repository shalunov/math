import IU1772ContinuumLarge
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Continuum
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}
theorem true_next (B : GroundZF M) (g : Generic P G) (rs : Next M r s)
    (si : Initial (extension P G) s) : Next (extension P G) r s :=
  ⟨rs.1,si,fun _ k l => rs.2.2 _ k ⟨l.1,ground_initial_of_initial P B g l.2⟩⟩

theorem outside (B : GroundZF M) (col : CollectionZF M) (h : Hyp M D L)
    (c : Capacity M n t e) (nt : Next M n t) (te : Next M t e)
    (f : Fits M e P.carrier) (cl : ClosedAt P n) (cc : ChainCondition P e) (g : Generic P G)
    (b : PowerSize (extension P G) t e)
    (rm : r ∈ extension P G) (ir : Infinite (extension P G) r) (ne : r ≠ n) :
    GCHAt (extension P G) r := by
  have W := ground_space P B
  have V := generic_space B g
  have sub := ground_subset_extension P (B.basic.checkFragment P) g
  have m := no_new_ordinals (height P B col) rm ir.1.1
  have i : Infinite M r := ⟨ground_initial_of_initial P B g ir.1,ir.2⟩
  obtain ⟨s,sm,rs,ps⟩ := h.gch r m i
  obtain ⟨q,rn,re,_⟩ := ends B c f cl cc g
  have big (k : e ⊆ r) : GCHAt (extension P G) r := by
    have es : e ∈ s := by
      by_cases l : e = r
      · exact l.symm ▸ rs.1
      exact rs.2.1.1.1 _ rs.1 _ (ord_cut te.2.1.1 i.1.1 k l)
    exact ⟨s,sub sm,true_next B g rs (large_initial B h c f g sm rs.2.1 es),
      large_power B h c f g m i k sm rs ps⟩
  rcases cases_site nt te i.1 with l|l|l|l
  · have rn' := ord_cut i.1.1 c.lower.reg.1.1 l ne
    have a := small_initial W c q rn rs.2.1 (next_below c.lower.reg.1 rs rn')
    obtain ⟨D,dn,_,k⟩ := c.lower.room
    exact ⟨s,sub sm,true_next B g rs a,same_power W V sub q c.lower.idx.1 dn k rn' ps⟩
  · subst r
    exact ⟨_,sub c.upper.tm,true_next B g te re.1,b⟩
  · exact big (fun _ k => l.symm ▸ k)
  exact big (fun _ k => i.1.1.1 _ l _ k)

def Law (N n t e : ZFSet.{u}) :=
  PowerSize N n e ∧ PowerSize N t e ∧
  (∀ r ∈ N, Infinite N r → r ≠ n → GCHAt N r) ∧
  (Regular N t → Next N n t ∧ Next N t e)

theorem law (B : GroundZF M) (col : CollectionZF M) (h : Hyp M D L)
    (c : Capacity M n t e) (nt : Next M n t) (te : Next M t e)
    (f : Fits M e P.carrier) (cl : ClosedAt P n) (cc : ChainCondition P e) (g : Generic P G)
    (b : Spectrum (extension P G) n t e) : Law (extension P G) n t e := by
  refine ⟨b.1,b.2.1,fun _ => outside B col h c nt te f cl cc g b.2.1,?_⟩
  intro k
  exact ⟨true_next B g nt k.1,true_next B g te (ends B c f cl cc g).2.2.1.1⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Continuum
end
