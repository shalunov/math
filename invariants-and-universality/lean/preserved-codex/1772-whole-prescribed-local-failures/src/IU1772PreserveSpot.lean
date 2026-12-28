import IU1772PreserveLarge
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Preserve
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem cases_site (nt : Next M n t) (te : Next M t e) (ir : Initial M r) :
    r ⊆ n ∨ r = t ∨ r = e ∨ e ∈ r := by
  have o := te.2.1.1
  rcases comparable ir.1 o with l|l
  · by_cases h : r = e
    · exact .inr (.inr (.inl h))
    have m := ord_cut ir.1 o l h
    rcases o.2.2 _ m _ te.1 with p|p|p
    · rcases nt.2.1.1.2.2 _ p _ nt.1 with q|q|q
      · exact .inl (fun _ x => nt.2.1.1.2.1 _ nt.1 _ q _ x)
      · exact .inl (fun _ x => q ▸ x)
      exact (nt.2.2 _ p ⟨q,ir⟩).elim
    · exact .inr (.inl p)
    exact (te.2.2 _ m ⟨p,ir⟩).elim
  by_cases h : e = r
  · exact .inr (.inr (.inl h.symm))
  exact .inr (.inr (.inr (ord_cut o ir.1 l h)))

variable {P : InternalForcing M} {G : Set P.Conditions}

theorem ends (B : GroundZF M) (c : Capacity M n t e)
    (f : Fits M e P.carrier) (cl : ClosedAt P n) (cc : ChainCondition P e) (g : Generic P G) :
    let N := extension P G
    NoShort M N n ∧ Regular N n ∧ Regular N e ∧ OldClub M N e := by
  have W := ground_space P B
  have V := generic_space B g
  have sub := ground_subset_extension P (B.basic.checkFragment P) g
  have he := c.index W
  have ix := indexed_below W he f.1 f.2
  have rn := c.lower.reg
  have re := c.upper.rt
  have q := no_short B c.lower.idx.1 rn.1.1 ix cl g
  have b := bounds_of_cc W he re c.upper.nt c.lower.nt ix cc
  have r : Thin.Reads P G (extension P G) (prod e e) := by
    intro X m
    obtain ⟨R,rm,_,z⟩ := reading P B g (W.prod he.1 he.1) m
    exact ⟨R,rm,z⟩
  obtain ⟨i,im,_,_⟩ := c.lower.room
  exact ⟨q,same_regular V sub q c.lower.idx.1 rn,
    remains_regular W V he.1 (sub he.1) re c.upper.nt c.lower.nt b g r,
    club_transfer W V he.1 (sub he.1) re c.upper.nt c.upper.reg c.lower.nt im b g r⟩

theorem small_initial (W : Space M) (c : Capacity M n t e)
    (q : NoShort M N n) (w : Regular N n) (a : Initial M r) (l : r ⊆ n) :
    Initial N r := by
  by_cases eq : r = n
  · exact eq.symm ▸ w.1
  have p := ord_cut a.1 c.lower.reg.1.1 l eq
  refine ⟨a.1,?_⟩
  rintro i m ⟨f,k,b⟩
  exact a.2 _ m ⟨_,q _ p _ (W.down c.lower.idx.1 (l m)) _ k b.1,b⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Preserve
end
