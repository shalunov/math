import IU1772CropGate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (W : Space M) (P : InternalForcing M)
    (hn : n ∈ M) (ht : t ∈ M) (hy : Pow M (prod t t) Y)
    (d : Iteration (together W P (firstOrder W hn ht hy)) n t e R B₀ V Γ) (im : i ∈ M)
local notation "Q₁" => Prefix.stage d im
local notation "C₁" => InternalForcing.carrier Q₁
local notation "O₁" => InternalForcing.orderCode Q₁
local notation "F₁" => Quotient.graph M C₁ (InternalForcing.carrier P)
variable (B : GroundZF M) {G : Set P.Conditions} (g₀ : Generic P G)
local notation "F₂" => graph_mem W (InternalForcing.carrier_mem Q₁) (InternalForcing.carrier_mem P)
local notation "S₁" => slice P Q₁ B F₂ g₀
local notation "Fg" => filterSet P G
local notation "Q₀" => firstOrder W hn ht hy
local notation "Np" => extension P G
local notation "A₀" => together W P Q₀
local notation "C₀" => InternalForcing.carrier A₀
local notation "O₀" => InternalForcing.orderCode A₀
local notation "H₀" => host M t C₀
local notation "H₁" => pull M (prod t t) C₁ H₀
local notation "p₀" => pair p (pair a b)
local notation "p₁" => pair p₀ f
local notation "b₀" => pair p (pair (a ∩ Z) (links a b Z))
local notation "b₁" => cropped e t p a b f Z
variable (s : i ⊆ e) (o : OrdinalSet i) (ji : j ∈ i) (jk : pair j K ∈ B₀)
local notation "jm" => Space.down W (Iteration.em d) (s ji)
local notation "Qⱼ" => Prefix.stage d jm
local notation "Cⱼ" => InternalForcing.carrier Qⱼ
local notation "Oⱼ" => InternalForcing.orderCode Qⱼ
local notation "Wⱼ" => wire M (prod t t) Cⱼ R j
local notation "Gⱼ" => guest M t Cⱼ K
local notation "Hⱼ" => pull M (prod t t) Cⱼ H₀
local notation "pⱼ" => pair p₀ (trim j t f)
local notation "bⱼ" => pair b₀ (trim j t (strip e t f Z))
include o in
theorem crop_legal (reps : ∀ j (je : j ∈ e), let Q := Prefix.stage d (W.down d.em je)
      ∃ N : Code P, wire M (prod t t) Q.carrier R j = pull M (prod t t) Q.carrier
        (lifted W P Q₀ n t (heights P B ht N)))
    (zm : Z ∈ M) (oz : OrdinalSet Z)
    (m : p₁ ∈ C₁) (h : Supported d im s p₁) (pa : touch f t ⊆ a) :
    b₁ ∈ C₁ := by
  obtain ⟨m₀,sm,u,_⟩ := (stage_iff d im s).mp m
  have m₀' := (crop_graph W P hn ht hy zm m₀).1
  have sm' := strip_small W hn d.em ht zm sm
  refine (stage_iff d im s).mpr ⟨m₀',sm',fun _ k => u (strip_sub k),?_⟩
  intro j
  induction j using ZFSet.inductionOn with
  | _ j ih =>
    intro ji K jk
    have je := s ji
    have jm₁ := W.down d.em je
    have sj : j ⊆ i := o.1 _ ji
    have oj := o.sub ji
    have q : pair b₀ (trim j t (strip e t f Z)) ∈ (Prefix.stage d jm₁).carrier := by
      obtain ⟨sub,v,w⟩ := short_iff.mp (trim_small W hn jm₁ ht sm')
      refine (stage_iff d jm₁ (d.ord.1 _ je)).mpr ⟨m₀',short_iff.mpr ⟨?_,v,w⟩,sub,?_⟩
      · exact fun _ k => (short_iff.mp sm').1 (mem_inter.mp k).1
      intro k l L a
      unfold Admitted
      rw [trim_twice (t := t) (f := strip e t f Z) (show k ⊆ j from oj.1 _ l)]
      exact Legal.cut (ih k l (sj l) L a)
    obtain ⟨N,eq⟩ := reps j je
    exact Crop.gate W P hn ht hy d im B s o ji jk N eq oz m h pa q
end MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
end
