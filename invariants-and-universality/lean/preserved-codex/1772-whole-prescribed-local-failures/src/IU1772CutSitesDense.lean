import IU1772CutSitesProjection
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.CutSites
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (W : Space M) (P Q : InternalForcing M)
    (d : Iteration (together W P Q) n t e R B₀ V Γ) (im : i ∈ M)
local notation "Q₁" => Prefix.stage d im
local notation "C₁" => InternalForcing.carrier Q₁
local notation "O₁" => InternalForcing.orderCode Q₁
local notation "F₁" => Quotient.graph M C₁ (InternalForcing.carrier P)
variable (B : GroundZF M) {G : Set P.Conditions} (g₀ : Generic P G)
local notation "F₂" => graph_mem W (InternalForcing.carrier_mem Q₁) (InternalForcing.carrier_mem P)
local notation "S₁" => slice P Q₁ B F₂ g₀
local notation "Fg" => filterSet P G
theorem inherited_dense (s : i ⊆ e) (o : OrdinalSet i)
    (am : A ∈ M) (dn : ∀ a : (Q₁).Conditions, ∃ b, (Q₁).le b a ∧ b.val ∈ A)
    (p : (S₁).Conditions) :
    ∃ q : (S₁).Conditions, (S₁).le q p ∧ q.val ∈ A := by
  have v := (((two (Q₁).carrier_mem (Q₁).order_mem).cons
    (W.down (Q₁).carrier_mem ((is_live W P Q d im B g₀ p.val).mp p.property).1)).cons am).cons F₂
  let X := ZFSet.sep (fun y => ∃ b ∈ C₁, b ∈ A ∧ pair b p.val ∈ O₁ ∧ pair b y ∈ F₁) P.carrier
  have xm : X ∈ M := sep_mem W P.carrier_mem v _
    (Test.someIn W (parameter v 3) ((Test.mem Slot.new (parameter v 1).up).and
      ((Test.edge W Slot.new (parameter v 2).up (parameter v 4).up).and
        (Test.edge W Slot.new input.up (parameter v 0).up))))
  obtain ⟨a,ag,h|h⟩ := meet_or_avoid W g₀ xm
  · obtain ⟨_,b,k,l,r,w⟩ := mem_sep.mp h
    have bm := (member P Q₁ B F₂ g₀).mpr ⟨k,a,ag,w⟩
    exact ⟨⟨b,bm⟩,(slice_le W P Q d im B g₀ bm p.property).mpr r,l⟩
  obtain ⟨v₀,c,cg,k⟩ := (member P Q₁ B F₂ g₀).mp p.property
  obtain ⟨r,_,ra,rc⟩ := g₀.directed ag cg
  obtain ⟨x,xp,w⟩ := (Quotient.projection W P Q d im s o (H := ∅)).2.2 ⟨p.val,v₀⟩ c r k rc
  obtain ⟨y,t,ya⟩ := dn x
  obtain ⟨b,m⟩ := parts W P Q d im y
  have l := (projects_iff W P Q d im (q := y) (p := b)).mpr m
  have br := projects_le W P Q d im (a := y) (b := x) (p := b) (q := r) l w t
  have yv := (Q₁).trans t xp
  exact (h b (P.trans br ra) (mem_sep.mpr ⟨b.property,y.val,y.property,ya,yv,l⟩)).elim
theorem decide_dense (s : i ⊆ e) (o : OrdinalSet i)
    (rm : K ∈ M) (xm : x ∈ M) (ym : y ∈ M)
    (p : (S₁).Conditions) :
    ∃ q : (S₁).Conditions, (S₁).le q p ∧ Verdict C₁ O₁ K x y q.val := by
  have tr : Transitive M := fun _ h _ l => W.down h l
  let X := ZFSet.sep (Verdict C₁ O₁ K x y) C₁
  have v := (((two (Q₁).carrier_mem (Q₁).order_mem).cons rm).cons xm).cons ym
  have m : X ∈ M := sep_mem W (Q₁).carrier_mem v _
    (verdictTest tr (parameter v 3) (parameter v 4) (parameter v 2) (parameter v 1)
      (parameter v 0) input)
  have dn (a : (Q₁).Conditions) : ∃ b, (Q₁).le b a ∧ b.val ∈ X := by
    by_cases h : Neg C₁ O₁ K (pair x y) a.val
    · exact ⟨a,(Q₁).refl a,mem_sep.mpr ⟨a.property,.inr h⟩⟩
    unfold Neg No at h
    push Not at h
    obtain ⟨b,u,k,v⟩ := h
    exact ⟨⟨b,u⟩,k,mem_sep.mpr ⟨u,.inl v⟩⟩
  obtain ⟨q,l,u⟩ := inherited_dense W P Q d im B g₀ s o m dn p
  exact ⟨q,l,(mem_sep.mp u).2⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.CutSites
end
