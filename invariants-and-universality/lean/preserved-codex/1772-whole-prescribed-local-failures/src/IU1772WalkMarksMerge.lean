import IU1772WalkMarksAdvance
import IU1772WalkMarksBelow
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.WalkMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade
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
variable (se : i ⊆ e) (oi : OrdinalSet i)
local notation "Cs" => InternalForcing.carrier S₁
local notation "Os" => InternalForcing.orderCode S₁
local notation "Rs" => roster d im


variable {p₂ a₂ b₂ f₂ p₃ a₃ b₃ f₃ : ZFSet.{u}}
local notation "L₂" => pair (pair p₂ (pair a₂ b₂)) f₂
local notation "L₃" => pair (pair p₃ (pair a₃ b₃)) f₃
local notation "startAt" => fun q => pair (pair q (pair ∅ ∅)) ∅
local notation "hs" => History S₁ H S a₂ b₂ a₃ b₃
local notation "st" => Stand H S

include oi in
theorem amalgamate (hd : D ∈ M) (dn : D ∈ n) (id : l ∈ D)
    (lay : Layout M Cs n t i a₂ b₂ f₂ a₃ b₃ f₃ S H)
    (m₂ : L₂ ∈ Cs) (m₃ : L₃ ∈ Cs)
    (s₂ : Supported d im se L₂) (s₃ : Supported d im se L₃)
    (q : P.Conditions) (qg : q ∈ G)
    (l₂ : pair q.val p₂ ∈ P.orderCode) (l₃ : pair q.val p₃ ∈ P.orderCode)
    (ot : OrdinalSet t) (wires : ∀ j (ji : j ∈ i), ∀ K, pair j K ∈ B₀ →
      let Q := Prefix.stage d (W.down d.em (se ji))
      ∃ N₁ : Code P, wire M (prod t t) Q.carrier R j =
        pull M (prod t t) Q.carrier (lifted W P Q₀ n t (heights P B ht N₁)))
    (prep : Prepares d i se S₁) (idx : Indexed Np Cs)
    (shape : Shaped Cs) (cl : ExactClosed S₁ n) :
    ∃ r : (S₁).Conditions, pair r.val L₂ ∈ Os ∧ pair r.val L₃ ∈ Os := by
  have V' := generic_space B g₀
  have inc := ground_subset_extension P (B.basic.checkFragment P) g₀
  obtain ⟨m,empty⟩ := empty_live W P hn ht hy d im B g₀ se dn (d.reg.1.1.sub dn) q qg
  let p : (S₁).Conditions := ⟨_,m⟩
  obtain ⟨I,hi,F,fm,sf⟩ := sort_short W hn d.reg.1 ot lay.points
  have im' := inc (W.down hn hi)
  obtain ⟨sub,sm,_⟩ := short_iff.mp lay.points
  have rm := ribbon_mem V' im' (S₁).carrier_mem (inc fm)
    (inc (short_iff.mp lay.slots).2.1) (inc sm)
    (inc (short_iff.mp lay.left.1).2.1) (inc lay.left.2.1)
    (inc (short_iff.mp lay.right.1).2.1) (inc lay.right.2.1)
  have k₂ := ((is_live W P Q₀ d im B g₀ _).mp m₂).1
  have k₃ := ((is_live W P Q₀ d im B g₀ _).mp m₃).1
  obtain ⟨r,l',v⟩ := run S₁ V' (inc hn) d.reg.1.1 ot sub hi sf rm idx shape cl p empty
    (fun _ zs u l h g => advance W P hn ht hy d im B g₀ se oi hd dn id lay k₂ k₃ s₂ s₃
      l₂ l₃ ot wires prep m zs u l h g)
  exact ⟨r,finish_pair W P hn ht hy d im B g₀ lay m₂ m₃ l₂ l₃ ot shape m r l' v⟩

include oi in
theorem amalgamation_cc (hd : D ∈ M) (dn : D ∈ n) (id : l ∈ D)
    (ot : OrdinalSet t) (wires : ∀ j (ji : j ∈ i), ∀ K, pair j K ∈ B₀ →
      let Q := Prefix.stage d (W.down d.em (se ji))
      ∃ N₁ : Code P, wire M (prod t t) Q.carrier R j =
        pull M (prod t t) Q.carrier (lifted W P Q₀ n t (heights P B ht N₁)))
    (prep : Prepares d i se S₁) (idx : Indexed Np Cs)
    (shape : Shaped Cs) (cl : ExactClosed S₁ n)
    (sel : Selection P (G := G) S₁ n t i (Supported d im se)) :
    ChainCondition S₁ t := by
  intro F fm isf
  obtain ⟨j,jt,k,kt,jk,p,q,x,y,xp,yq,l,r,sx,sy,u,v,w,wg,wu,wv,a,b,f,c,h,g,S,H,eq,eq',lay⟩ :=
    sel _ fm isf
  have xm := x.property
  have ym := y.property
  rw [eq] at xm sx
  rw [eq'] at ym sy
  obtain ⟨z,zx,zy⟩ := amalgamate W P hn ht hy d im B g₀ se oi hd dn id lay xm ym sx sy
    w wg wu wv ot wires prep idx shape cl
  refine ⟨j,jt,k,kt,jk,p,q,xp,yq,z,(S₁).trans (q := x) ?_ l,(S₁).trans (q := y) ?_ r⟩
  · rwa [eq]
  rwa [eq']
end MixedBV.Ground.Relative.Native.Signed.Fusion.WalkMarks
end
