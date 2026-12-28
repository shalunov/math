import IU1772TailsIndex
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Tails
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (b₀ : Bank M D U A R) (hi : i ∈ D)

theorem encoded_coordinate (im : I ∈ M) (v : El I → b₀.forcing.Conditions)
    (ev : Encoded M (fun k => (v k).val)) :
    Encoded M (fun k => (b₀.read hi (v k)).val) := by
  have W := b₀.space
  obtain ⟨F,fm,r⟩ := ev
  obtain ⟨rm,_,read⟩ := b₀.read_code hi
  let R₁ := pairSep (fun p y => pair i y ∈ p) b₀.forcing.carrier (b₀.site hi).carrier
  let E₁ := pairSep (fun k y => ∃ p ∈ M, pair k p ∈ F ∧ pair p y ∈ R₁) I (b₀.site hi).carrier
  have a := two fm rm
  have em : E₁ ∈ M := relation W im (b₀.site hi).carrier_mem a _
    (((Test.edge W Slot.new.up.up Slot.new (parameter a 0).up.up.up).and
      (Test.edge W Slot.new Slot.new.up (parameter a 1).up.up.up)).ex)
  refine ⟨E₁,em,?_⟩
  intro k y
  rw [rel_pair]
  constructor
  · rintro ⟨_,_,p,_,u,w⟩
    rw [(r k p).mp u] at w
    exact (read (v k) y).mp w
  rintro rfl
  exact ⟨k.property,(b₀.read hi (v k)).property,_,W.down b₀.forcing.carrier_mem (v k).property,
    (r k _).mpr rfl,(read (v k) _).mpr rfl⟩

theorem tag_closed (P : InternalForcing M) (jm : j ∈ M) (l : Link U A R i j P)
    (hn : n ∈ M) (cl : ClosedAt P n) : ClosedAt (b₀.site hi) n := by
  intro I u v ev cmp
  have all (k) : ∃ p : P.Conditions, (v k).val = pair j p.val := by
    obtain ⟨p,x,e⟩ := (l.1 _).mp (v k).property
    exact ⟨⟨p,x⟩,e⟩
  choose p eq using all
  have m : Encoded M (fun k => pair j (p k).val) := (funext eq) ▸ ev
  have W := b₀.space
  have c := (unpack W (W.down hn u) (singleton_mem W jm) P.carrier_mem
    (fun _ => mem_singleton.mpr rfl) (fun k => (p k).property) m).2
  have lower {a z} (le : (b₀.site hi).le (v a) (v z)) : P.le (p a) (p z) := by
    have k := (b₀.site_le hi).mp le
    rw [eq,eq] at k
    exact (l.2 _ (p a).property _ (p z).property).mp k
  obtain ⟨a,h⟩ := cl I u p c (fun i j => (cmp i j).imp lower lower)
  refine ⟨⟨_,(l.1 _).mpr ⟨_,a.property,rfl⟩⟩,?_⟩
  intro k
  apply (b₀.site_le hi).mpr
  rw [eq k]
  exact (l.2 _ a.property _ (p k).property).mpr (h k)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tails
end
