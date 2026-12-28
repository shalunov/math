import IU1772NumbersEqual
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
theorem section_below (W : Space N) (xa : Indexed N X) (ym : Y ∈ N)
    (fm : f ∈ N) (h : Onto X Y f) : Below N Y X := by
  let R := pairSep (fun y x => pair x y ∈ f) Y X
  have a := two fm ym
  have rm : R ∈ N := relation W ym xa.1 a _ (Test.edge W Slot.new Slot.new.up (parameter a 0).up.up)
  have all : ∀ y ∈ Y, ∃ x ∈ X, pair y x ∈ R := by
    intro y k
    obtain ⟨x,l,p⟩ := h.2 _ k
    exact ⟨x,l,rel_pair.mpr ⟨k,l,p⟩⟩
  obtain ⟨F,m,b,r⟩ := selected_fn W ym xa rm all
  exact ⟨F,m,b,fun _ _ _ p q =>
    single_value h.1 (rel_pair.mp (r _ _ p)).2.2 (rel_pair.mp (r _ _ q)).2.2⟩

theorem cell_bound (W : Space M) (H : Hyp M D L) (c : Capacity M n t e)
    (u : Fits M e U) (b : Fits M t X) (m : K ∈ M) (s : K ⊆ prod X U)
    (l : ∀ a ∈ X, Below M (payload U K a) t) : Below M K t := by
  have tm := c.lower.tm
  have ix := indexed_below W c.upper.idx b.1 b.2
  have iu := indexed_below W (c.index W) u.1 u.2
  have q := join_family W H ix c.upper.idx iu m l
  have a := collect_mem W u.1 b.1 m
  have p : Fits M t (prod X t) := b.prod W tm c.upper.sq
    ⟨tm,identity_below W tm (fun _ h => h)⟩
  have r : Fits M t (collect U X K) := ⟨a,compose_injections W a p.1 tm q p.2⟩
  refine ((b.prod W tm c.upper.sq r).sub W tm m ?_).2
  intro z h
  obtain ⟨x,l,y,v,rfl⟩ := mem_prod.mp (s h)
  exact pair_mem_prod.mpr ⟨l,collect_iff.mpr ⟨v,x,l,h⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Numbers
end
