import IU1772CropProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Compact
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem filter_bound (W : Space M) {P : InternalForcing M} (hn : n ∈ M) (o : OrdinalSet n)
    (idx : Indexed M P.carrier) (closed : ClosedAt P n) {G : Set P.Conditions}
    (gen : Generic P G) (hi : I ∈ n) (v : El I → P.Conditions)
    (ev : Encoded M (fun i => (v i).val)) (mem : ∀ i, v i ∈ G) :
    ∃ q ∈ G, ∀ i, P.le q (v i) := by
  have im := W.down hn hi
  obtain ⟨V,vm,k⟩ := ev
  let F := pairSep (fun a p => split M a fun i _ => pair i p ∈ V) (prod I I) P.carrier
  have r := two vm im
  have fm : F ∈ M := relation W (W.prod im im) P.carrier_mem r _
    (splitTest W Slot.new.up (fun w i _ => pair i w.1 ∈ V)
      (Test.edge W Slot.new.up Slot.new.up.up (parameter r 0).up.up.up.up))
  obtain ⟨q,qg,a⟩ := generic_choices W hn o idx closed gen hi im fm
  refine ⟨q,qg,?_⟩
  intro i
  rcases a i.val i.property with ⟨y,_,p,_,l,h⟩|h
  · have eq := (k i p).mp (split_iff.mp (rel_pair.mp h).2.2).2.2
    rw [eq] at l
    exact l
  obtain ⟨s,_,sq,sv⟩ := gen.directed qg (mem i)
  have z := W.down im i.property
  have event : pair (pair i.val i.val) (v i).val ∈ F := rel_pair.mpr
    ⟨pair_mem_prod.mpr ⟨i.property,i.property⟩,(v i).property,
      split_iff.mpr ⟨z,z,(k i _).mpr rfl⟩⟩
  exact (h _ i.property _ s.property sq ⟨_,(v i).property,sv,event⟩).elim

theorem coded_back (W : Space N) (inc : M ⊆ N) (ns : NoShort M N n) (hn : n ∈ M)
    (hi : I ∈ n) (cm : C ∈ M) {v : El I → ZFSet.{u}}
    (ev : Encoded N v) (k : ∀ i, v i ∈ C) : Encoded M v := by
  obtain ⟨f,m,fn,l⟩ := encoded_fn W (W.down (inc hn) hi) (inc cm) ev k
  exact ⟨f,ns _ hi _ cm _ m fn,fun i _ => ⟨fun h => (fn.2 _ i.property).unique h (l i),
    fun e => e.symm ▸ l i⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Compact
end
