import IU1772SingularsSurvive
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Singulars
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}
theorem width_at (B : GroundZF M) (h : Hyp M D L) (c : Capacity M n t e)
    (nt : Next M n t) (te : Next M t e) (f : Fits M e P.carrier)
    (g : Generic P G) (law' : Law (extension P G) n t e)
    (q : NoShort M (extension P G) n) (rn : Regular (extension P G) n)
    (re : Regular (extension P G) e) (am : a ∈ M) (ia : Infinite (extension P G) a) :
    Width M (extension P G) a := by
  have W := ground_space P B
  have sub := ground_subset_extension P (B.basic.checkFragment P) g
  have i : Infinite M a := ⟨ground_initial_of_initial P B g ia.1,ia.2⟩
  by_cases l : a = n
  · subst a
    exact ⟨t,c.lower.tm,nt,.inr ⟨e,c.upper.tm,te,law'.1⟩⟩
  obtain ⟨b,bm,ab,_⟩ := h.gch a am i
  have p : Initial (extension P G) b := by
    rcases cases_site nt te ab.2.1 with v|v|v|v
    · exact small_initial W c q rn ab.2.1 v
    · subst b
      rcases nt.2.1.1.2.2 _ ab.1 _ nt.1 with j|j|j
      · exact (ab.2.2 _ nt.1 ⟨j,c.lower.reg.1⟩).elim
      · exact (l j).elim
      exact (nt.2.2 _ ab.1 ⟨j,i.1⟩).elim
    · exact v.symm ▸ re.1
    exact large_initial B h c f g bm ab.2.1 v
  obtain ⟨s,_,as',sz⟩ := law'.2.2.1 _ (sub am) ia l
  have j := true_next B g ab p
  have sb := next_below p as' j.1
  have bs := next_below as'.2.1 j as'.1
  have k : s = b := ZFSet.ext fun _ => ⟨fun x => sb x,fun x => bs x⟩
  exact ⟨_,bm,ab,.inl (k ▸ sz)⟩

def SingularLaw (N : ZFSet.{u}) :=
  ∀ r ∈ N, Singular N r → StrongLimit N r ∧ GCHAt N r

theorem singulars (B : GroundZF M) (z : CollectionZF M) (h : Hyp M D L)
    (c : Capacity M n t e) (nt : Next M n t) (te : Next M t e)
    (f : Fits M e P.carrier) (cl : ClosedAt P n) (cc : ChainCondition P e) (g : Generic P G)
    (law' : Law (extension P G) n t e) : SingularLaw (extension P G) := by
  intro r rm s
  have W := ground_space P B
  have sub := ground_subset_extension P (B.basic.checkFragment P) g
  have m := no_new_ordinals (height P B z) rm s.1.1.1
  obtain ⟨q,rn,re,_⟩ := ends B c f cl cc g
  have ne : r ≠ n := fun k => not_regular s (k.symm ▸ rn)
  obtain ⟨D,dn,i,hi⟩ := c.lower.room
  have high : High n n := fun _ k => larger W (W.down c.lower.idx.1 dn) dn hi c.lower.idx.1 c.lower.reg k
  obtain ⟨O,om,o,_⟩ := digits W c.lower.idx.1 c.lower.reg.1.1 high dn
  refine ⟨strong W h om o (generic_space B g) sub m s ?_,law'.2.2.1 _ rm s.1 ne⟩
  exact fun _ k ia => width_at B h c nt te f g law' q rn re (W.down m k) ia

theorem collapse_iff (B : GroundZF M) (h : Hyp M D L) (c : Capacity M n t e)
    (nt : Next M n t) (g : Generic P G) :
    Regular (extension P G) t ↔ ¬ Below (extension P G) t n := by
  have W := ground_space P B
  have V := generic_space B g
  have sub := ground_subset_extension P (B.basic.checkFragment P) g
  refine ⟨fun k => k.1.2 _ nt.1,?_⟩
  intro no
  obtain ⟨D,dn,i,hi⟩ := c.lower.room
  have high : High n n := fun _ k => larger W (W.down c.lower.idx.1 dn) dn hi c.lower.idx.1 c.lower.reg k
  obtain ⟨O,om,o,_⟩ := digits W c.lower.idx.1 c.lower.reg.1.1 high dn
  have inf : Infinite M n := by
    refine ⟨c.lower.reg.1,?_⟩
    intro f
    obtain ⟨x,l,s⟩ := f.2.1 ⟨_,dn,rfl⟩
    obtain ⟨y,k,a⟩ := high x l
    rcases s.2.2 y k with j|j
    · exact mem_asymm a j
    subst y
    exact mem_asymm a a
  refine survives W h om o V sub c.lower.tm inf nt ⟨nt.2.1.1,?_⟩
  intro j l b
  exact no (compose_injections V (sub c.lower.tm) (sub (W.down c.lower.tm l))
    (sub c.lower.idx.1) b (lift_injection sub (previous W c.lower.tm nt l)))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Singulars
end
