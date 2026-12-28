import IU1772StackEvaluation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem coded (W : Space N) (sub : M ⊆ N) (hm : H ∈ M) (rm : r ∈ M)
    (ir : Infinite N r) (vm : V ∈ M) (um : U ∈ M) (zm : Z ∈ M) (fn₁ : F ∈ N)
    (ym : y ∈ N) (old : ∀ a ∈ N, IsFunc H r a → a ∈ M)
    (bits : ∀ i ∈ H, ∃ a ∈ r, Bit N V U Z F y i a) :
    ∃ p ∈ M, Assembled N V U Z F H r y p := by
  let R := pairSep (Bit N V U Z F y) H r
  have v := (((two (sub vm) (sub um)).cons (sub zm)).cons fn₁).cons ym
  have m : R ∈ N := relation W (sub hm) (sub rm) v _
    (bitTest W (parameter v 3).up.up (parameter v 4).up.up (parameter v 2).up.up
      (parameter v 1).up.up (parameter v 0).up.up Slot.new.up Slot.new)
  have all (i) (hi : i ∈ H) : ∃ a ∈ r, pair i a ∈ R := by
    obtain ⟨a,k,j⟩ := bits i hi
    exact ⟨_,k,rel_pair.mpr ⟨hi,k,j⟩⟩
  obtain ⟨p,m',k,q⟩ := selected_fn W (sub hm) (self_index W (sub rm) ir) m all
  exact ⟨p,old _ m' k,k,fun _ _ _ _ w => (rel_pair.mp (q _ _ w)).2.2⟩

theorem encode_all (W : Space N) (inc : M ⊆ N) (hm : H ∈ M) (rm : r ∈ M)
    (vm : V ∈ M) (um : U ∈ M) (fn₁ : F ∈ N) (q : Directory M V U A r H Z)
    (v : IsFunc D L V) (hs : H ⊆ D) (ac : Accum L V T E H r)
    (pr : Pow N r Y) (po : Pow M (prod H r) K) (ix : Indexed N K)
    (all : ∀ y ∈ Y, ∃ p ∈ M, Assembled N V U Z F H r y p) : Below N Y K := by
  let R := pairSep (Assembled N V U Z F H r) Y K
  have a := (((((two (inc vm) (inc um)).cons (inc q.1)).cons fn₁).cons (inc hm)).cons (inc rm))
  have m : R ∈ N := relation W pr.1 ix.1 a _
    (assembledTest W (parameter a 4).up.up (parameter a 5).up.up
      (parameter a 3).up.up (parameter a 2).up.up (parameter a 1).up.up
      (parameter a 0).up.up Slot.new.up Slot.new)
  refine thin_relation W pr.1 ix m ?_ ?_
  · intro y b
    obtain ⟨p,l,u⟩ := all y b
    have k := (po.2 p).mpr ⟨l,u.1.1⟩
    exact ⟨p,k,rel_pair.mpr ⟨b,k,u⟩⟩
  intro x y p b c
  obtain ⟨x₁,_,t⟩ := rel_pair.mp b
  obtain ⟨y₁,_,w⟩ := rel_pair.mp c
  exact assembled_same v q hs ac ((pr.2 x).mp x₁).2 ((pr.2 y).mp y₁).2 t w
end MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
end
