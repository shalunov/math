import IU1772WalkMarksRun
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
theorem agreeing (ot : OrdinalSet t) (su : S ⊆ t) (sub : v ⊆ S)
    (k : ∀ x ∈ S, x ∈ Z → Faithful (insert x x) v c a b) :
    Faithful Z v c a b := by
  constructor
  · exact fun _ l h => (k _ (sub l) h).1 _ l (mem_insert _ _)
  intro x xv xz y yv yz
  rcases ot.2.2 _ (su (sub xv)) _ (su (sub yv)) with h|h|h
  · exact (k _ (sub yv) yz).2 _ xv (mem_insert_of_mem _ h) _ yv (mem_insert _ _)
  · subst y
    exact (k _ (sub xv) xz).2 _ xv (mem_insert _ _) _ xv (mem_insert _ _)
  exact (k _ (sub xv) xz).2 _ xv (mem_insert _ _) _ yv (mem_insert_of_mem _ h)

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

theorem past_of_history (ot : OrdinalSet t) (lay : Layout M Cs n t i a₂ b₂ f₂ a₃ b₃ f₃ S H)
    (m : p₁ ∈ Cs) (hist : hs Z ⟨_,m⟩) :
    Past H S Z a₂ b₂ a₃ b₃ a b f := by
  have ma := ((is_live W P Q₀ d im B g₀ _).mp m).1
  have go (x) (xs : x ∈ S) (xz : x ∈ Z) :
      Past H S (insert x x) a₂ b₂ a₃ b₃ a b f := by
    obtain ⟨⟨r,rm⟩,l,g⟩ := hist _ xs xz
    change pair p₁ r ∈ Os at l
    change Stand H S (insert x x) a₂ b₂ a₃ b₃ r at g
    obtain ⟨_,q,u,rfl,_,v,rfl,v',w',rfl,h⟩ := g
    have mb := ((is_live W P Q₀ d im B g₀ _).mp rm).1
    have z := (slice_le W P Q₀ d im B g₀ m rm).mp l
    obtain ⟨ab,s⟩ := (stage_order d ma mb).mp z
    exact past_mono h (restrict_graph W P hn ht hy (pair_mem_prod.mp (Prefix.bounded d ma)).1
      (pair_mem_prod.mp (Prefix.bounded d mb)).1 ab) s
  have sub := (short_iff.mp lay.points).1
  refine ⟨fun _ xs xz => (go _ xs xz).1 _ xs (mem_insert _ _),?_,
    agreeing ot sub lay.first (fun _ xs xz => (go _ xs xz).2.2.1),
    agreeing ot sub lay.second (fun _ xs xz => (go _ xs xz).2.2.2)⟩
  intro j x z k r
  have zt := (pair_mem_prod.mp (pair_mem_prod.mp ((short_iff.mp lay.slots).1 k)).2).2
  exact (go _ (lay.marked.1 (touches k zt)) r).2.1 _ _ _ k (mem_insert _ _)

end MixedBV.Ground.Relative.Native.Signed.Fusion.WalkMarks
end
