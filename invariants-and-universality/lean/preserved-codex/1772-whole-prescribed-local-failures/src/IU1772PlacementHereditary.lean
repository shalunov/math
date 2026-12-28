import IU1772PlacementRekey
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Placement
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem pairs (b : PairClosed A) (x : X ⊆ A) (y : Y ⊆ A) : prod X Y ⊆ A := by
  intro z h
  obtain ⟨r,m,s,n,rfl⟩ := mem_prod.mp h
  exact b _ (x m) _ (y n)

theorem included (sub : M ⊆ N) (st : Stable N χ) (ec : e ∈ χ)
    (o : OrdinalSet e) (m : Fits M e U) (s : U ⊆ sectionH N χ) :
    U ∈ sectionH N χ :=
  st.2.2.2.1 _ (sub m.1) s ⟨e,ec,o,lift_injection sub m.2⟩

theorem raw_below (sub : M ⊆ N) (st : Stable N χ) (ec : e ∈ χ)
    (c : Capacity M n t e) (u : U ∈ sectionH N χ) :
    raw M U n t e ⊆ sectionH N χ := by
  have tr := st.2.1
  have oc := st.1.1.1
  have te := c.upper.nt
  have nt := c.lower.nt
  have tc := oc.1 _ ec _ te
  have a : t ⊆ sectionH N χ := tr _ (st.2.2.1 tc)
  have l : insert t t ⊆ sectionH N χ := fun _ m =>
    (mem_insert_iff.mp m).elim (fun h => h.symm ▸ st.2.2.1 tc) (fun h => a h)
  have z := st.2.2.2.2.1
  refine pairs z (tr _ u) ?_
  intro f k
  obtain ⟨m,fm,x,xn,xo,b⟩ := short_iff.mp k
  have s : entries e t ⊆ sectionH N χ :=
    pairs z (tr _ (st.2.2.1 ec)) (pairs z l a)
  exact st.2.2.2.1 _ (sub fm) (fun _ y => s (m y))
    ⟨x,oc.1 _ (oc.1 _ tc _ nt) _ xn,xo,lift_injection sub b⟩

theorem config_below (W : Space M) (sub : M ⊆ N) (st : Stable N χ) (ec : e ∈ χ)
    (c : Capacity M n t e) (u : U ∈ sectionH N χ)
    (a : A ⊆ sectionH N χ) (om : O ∈ M) (hm : H ∈ M) (je : j ∈ e)
    (p : Fits M e (raw M U n t e)) (k : K ∈ books M (raw M U n t e) t)
    (cm : C ∈ M) (s : C ⊆ raw M U n t e) :
    config M t A O H j K C ⊆ sectionH N χ := by
  have em := c.upper.tm
  have tm := c.lower.tm
  have oe := c.upper.rt.1.1
  have v := raw_below sub st ec c u
  have cs : C ⊆ sectionH N χ := fun _ w => v (s w)
  have fit := p.sub W em cm s
  have pc := st.2.2.2.2.1
  have t' := st.2.1 _ (st.2.2.1 (st.1.1.1.1 _ ec _ c.upper.nt))
  have tt := pairs pc t' t'
  have x := c.join W (c.mid W) (c.mid W)
  have through {Y Z} (f : Fits M e Y) (l : Y ⊆ sectionH N χ)
      (m : Z ∈ M) (b : Z ⊆ Y) : Z ∈ sectionH N χ :=
    included sub st ec oe (f.sub W em m b) (fun _ w => l (b w))
  obtain ⟨b,km,_⟩ := books_iff.mp k
  exact seed_sub.mpr ⟨st.2.2.1 (st.1.1.1.1 _ ec _ je),
    through (c.join W x p) (pairs pc tt v) km b,included sub st ec oe fit cs,
    through (c.join W fit fit) (pairs pc cs cs) (Prefix.order_mem W cm om) rel_sub,
    through (c.join W x fit) (pairs pc tt cs) (guest_mem W tm cm km) rel_sub,
    through (c.join W x fit) (pairs pc tt cs) (pull_mem W (W.prod tm tm) cm hm) rel_sub,a⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Placement
end
