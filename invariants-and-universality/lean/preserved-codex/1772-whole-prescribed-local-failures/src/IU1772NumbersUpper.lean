import IU1772NumbersBound
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Numbers
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}
theorem upper (B : GroundZF M) (h : Hyp M D L) (dn : D ∈ n) (hi : i ∈ D)
    (c : Capacity M n t e) (te : Next M t e)
    (f : Fits M e P.carrier) (cl : ClosedAt P n) (cc : ChainCondition P e) (g : Generic P G)
    (b : Fits M t X) (pc : Pow (extension P G) X Y) : Below (extension P G) Y e := by
  have W := ground_space P B
  have V := generic_space B g
  have sub := ground_subset_extension P (B.basic.checkFragment P) g
  have ix := indexed_below W (c.index W) f.1 f.2
  have em := c.upper.tm
  have p := c.short W h dn hi (c.join W
    ⟨b.1,compose_injections W b.1 c.lower.tm em b.2 (c.mid W).2⟩ f)
  have hs := filterSet_mem_extension P (B.basic.checkFragment P) g
  obtain ⟨R,m,r,s⟩ := reader_graph V (sub b.1) hs (sub p.1) pc
  have re := (ends B c f cl cc g).2.2.1
  have k := high_index V (sub em) re te.1 c.lower.nt
  have bp := lift_injection sub p.2
  refine compose_injections V pc.1 (sub p.1) (sub em)
    (section_below V (indexed_below V k (sub p.1) bp) pc.1 m ⟨r,?_⟩) bp
  intro y u
  have ym := ((pc.2 _).mp u).1
  obtain ⟨F,fm,_,a⟩ := reading P B g b.1 ym
  obtain ⟨K,km,l,q,ag⟩ := compress W h ix em te cc b.1 fm
  have sz := cell_bound W h c f b km l (fun _ v => (q _ v).2)
  have kp : K ∈ Short M e (prod X P.carrier) :=
    short_iff.mpr ⟨l,km,t,te.1,c.upper.reg.1.1,sz⟩
  refine ⟨_,kp,(s K kp y u).mpr ?_⟩
  intro x j
  rw [a x j,← ag G g x j]
  constructor
  · rintro ⟨p,hp,z⟩
    exact ⟨_,(mem_filterSet P G p).mpr hp,z⟩
  · rintro ⟨p,hp,z⟩
    have w := (pair_mem_prod.mp (l z)).2
    exact ⟨⟨p,w⟩,(mem_filterSet P G ⟨p,w⟩).mp hp,z⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Numbers
end
