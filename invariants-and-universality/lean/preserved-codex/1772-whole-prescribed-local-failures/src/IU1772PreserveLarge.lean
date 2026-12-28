import IU1772PreserveMove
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

theorem size_above (W : Space M) (h : Hyp M D L) (c : Capacity M n t e)
    (f : Fits M e X) (rm : r ∈ M) (ir : Initial M r) (er : e ∈ r) (k : i ∈ r) :
    SmallIn M r (prod i X) := by
  have he := c.index W
  have re := c.upper.rt
  have idx := higher_index W he re er rm ir ⟨_,c.upper.nt,_,c.lower.nt⟩
  have im := indexed_part W idx ir.1 k
  have m := W.prod im.1 f.1
  rcases comparable (ir.1.sub k) re.1.1 with l|l
  · have u : Fits M e i := ⟨im.1,identity_below W im.1 l⟩
    exact ⟨_,er,re.1.1,(c.join W u f).2⟩
  have high : High e e := fun _ j => larger W c.lower.tm c.upper.nt c.lower.nt he.1 re j
  obtain ⟨O,om,q,s⟩ := digits W he.1 re.1.1 high c.upper.nt
  have sq := large_square W h om q he re.1 s c.sq im (ir.1.sub k) l
  have b := compose_injections W f.1 he.1 im.1 f.2 (identity_below W he.1 l)
  exact ⟨_,k,ir.1.sub k,compose_injections W m (W.prod im.1 im.1) im.1
    (times W im.1 im.1 f.1 im.1 (identity_below W im.1 (fun _ g => g)) b) sq⟩

variable {P : InternalForcing M} {G : Set P.Conditions}

theorem large_initial (B : GroundZF M) (h : Hyp M D L) (c : Capacity M n t e)
    (f : Fits M e P.carrier) (g : Generic P G) (rm : r ∈ M) (ir : Initial M r) (er : e ∈ r) :
    Initial (extension P G) r := by
  have W := ground_space P B
  refine initial_preserved P B g rm ir ?_
  rintro i k ⟨F,fm,q,p⟩
  obtain ⟨a,ar,_,l⟩ := size_above W h c f rm ir er k
  have im := W.down rm k
  have ix := indexed_below W (c.index W) f.1 f.2
  have ri := higher_index W (c.index W) c.upper.rt er rm ir ⟨_,c.upper.nt,_,c.lower.nt⟩
  have id := Indexed.product W h (indexed_part W ri ir.1 k) ix
  let R := pairSep (fun x z => pair z x ∈ F) r (prod i P.carrier)
  have v := two fm im
  have m : R ∈ M := relation W rm id.1 v _ (Test.edge W Slot.new Slot.new.up (parameter v 0).up.up)
  have b := thin_relation W rm id m (by
    intro x y
    obtain ⟨z,k,w⟩ := p x y
    exact ⟨z,k,rel_pair.mpr ⟨y,k,w⟩⟩) (by
    intro x y z b d
    obtain ⟨_,k,w⟩ := rel_pair.mp b
    exact (q.2 _ k).unique w (rel_pair.mp d).2.2)
  exact ir.2 _ ar (compose_injections W rm id.1 (W.down rm ar) b l)

theorem large_cof (B : GroundZF M) (h : Hyp M D L) (c : Capacity M n t e)
    (f : Fits M e P.carrier) (g : Generic P G) (rm : r ∈ M) (dm : u ∈ M)
    (a : Cof M r u) (ed : e ∈ u) : Cof (extension P G) r u := by
  have W := ground_space P B
  obtain ⟨_,_,q,_⟩ := a.2.1
  obtain ⟨y,m,_⟩ := q.2 _ ed
  have ne : Nonvoid r := ⟨_,(pair_mem_prod.mp (q.1 m)).2,rfl⟩
  refine cofinality_preserved P B g rm dm ne a ?_
  rintro j k ⟨F,fm,l⟩
  obtain ⟨x,xr,_,b⟩ := size_above W h c f dm (cof_initial W rm dm a) ed k
  exact a.2.2 _ xr (reindex W rm (W.prod (W.down dm k) f.1) (W.down dm xr) ne b fm l)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Preserve
end
