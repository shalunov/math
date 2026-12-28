import IU1772ContinuumSmall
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
theorem large_power (B : GroundZF M) (h : Hyp M D L) (c : Capacity M n t e)
    (f : Fits M e P.carrier) (g : Generic P G) (rm : r ∈ M)
    (ir : Infinite M r) (er : e ⊆ r) (sm : s ∈ M)
    (rs : Next M r s) (a : PowerSize M r s) :
    PowerSize (extension P G) r s := by
  have W := ground_space P B
  have V := generic_space B g
  have sub := ground_subset_extension P (B.basic.checkFragment P) g
  have he := c.index W
  have re := c.upper.rt
  have high : High e e := fun _ j => larger W c.lower.tm c.upper.nt c.lower.nt he.1 re j
  obtain ⟨O,om,q,d⟩ := digits W he.1 re.1.1 high c.upper.nt
  have idx := self_index W rm ir
  have sq := large_square W h om q he re.1 d c.sq idx ir.1.1 er
  have j := compose_injections W f.1 he.1 rm f.2 (identity_below W he.1 er)
  have xm := W.prod rm f.1
  have k := compose_injections W xm (W.prod rm rm) rm
    (times W rm rm f.1 rm (identity_below W rm (fun _ l => l)) j) sq
  obtain ⟨X,px⟩ := W.power xm
  obtain ⟨A,am,m,u,um,v,b⟩ := a
  have pa : Pow M r A := by
    refine ⟨am,fun z => ⟨fun l => ⟨W.down am l,?_⟩,
      fun l => (m z l.1).mpr (fun _ k => l.2 k)⟩⟩
    exact fun _ k => (m z (W.down am l)).mp l _ k
  have ai := Indexed.power W h idx pa
  have lo := section_below W ai sm um ⟨v.1,b⟩
  have up := compose_injections W px.1 am sm (power_inj W xm rm px pa k) ⟨u,um,v⟩
  obtain ⟨Y,py⟩ := V.power (sub rm)
  have ay : A ⊆ Y := fun z l => (py.2 z).mpr ⟨sub (W.down am l),((pa.2 z).mp l).2⟩
  have lower₁ := compose_injections V (sub sm) (sub am) py.1 (lift_injection sub lo)
    (identity_below V (sub am) ay)
  have es : e ∈ s := by
    by_cases l : e = r
    · exact l.symm ▸ rs.1
    exact rs.2.1.1.1 _ rs.1 _ (ord_cut re.1.1 ir.1.1 er l)
  have si := large_initial B h c f g sm rs.2.1 es
  have iz := self_index V (sub sm) (show Infinite (extension P G) s from
    ⟨si,fun w => ir.2 ⟨ir.1.1,w.2.2 _ rs.1,fun _ l => w.2.2 _ (si.1.1 _ rs.1 _ l)⟩⟩)
  have xu := lift_injection sub up
  obtain ⟨F,fm,t₁⟩ := power_count P B g rm px py
  have yx := section_below V (indexed_below V iz (sub px.1) xu) py.1 fm t₁
  refine ⟨Y,py.1,?_,bernstein V py.1 (sub sm)
    (compose_injections V py.1 (sub px.1) (sub sm) yx xu) lower₁⟩
  intro z l
  exact ⟨fun w _ a => ((py.2 _).mp w).2 a,fun a => (py.2 z).mpr ⟨l,fun _ w => a _ w⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Continuum
end
