import IU1772ShadeMerge
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Shade
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits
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
local notation "D₁" => raw M C₀ n t e
local notation "lit" => light M D₁ V t Γ B₀ O₁
local notation "paint" => color M D₁ V t Γ B₀ O₁ i Z b₂ b₃ H f p₁
local notation "ink" => ZFSet.sep paint a

local notation "new₀" => pair p (pair (insert Z a) (plant Z b ink))
local notation "new₁" => pair new₀ (f ∪ column H Z)
variable (ji : j ∈ i) (jk : pair j K ∈ B₀)
local notation "jm" => Space.down W (Iteration.em d) (se ji)
local notation "Qⱼ" => Prefix.stage d jm
local notation "Cⱼ" => InternalForcing.carrier Qⱼ
local notation "Oⱼ" => InternalForcing.orderCode Qⱼ
local notation "Gⱼ" => guest M t Cⱼ K
local notation "Hⱼ" => pull M (prod t t) Cⱼ H₀
local notation "pj" => pair p₀ (trim j t f)
local notation "Wj" => wire M (prod t t) Cⱼ R j
local notation "nj" => pair new₀ (trim j t (f ∪ column H Z))

include oi jk in
theorem compare_mark (lay : Layout M Cs n t i a₂ b₂ f₂ a₃ b₃ f₃ S H)
    (m₁ : p₁ ∈ C₁) (m₂ : L₂ ∈ C₁) (m₃ : L₃ ∈ C₁)
    (s₂ : Supported d im se L₂) (s₃ : Supported d im se L₃)
    (l₂ : pair p p₂ ∈ P.orderCode) (l₃ : pair p p₃ ∈ P.orderCode)
    (low : Under p₁ Z) (pa : Past H S Z a₂ b₂ a₃ b₃ a b f) (zt : Z ∈ t)
    (ot : OrdinalSet t)  
    (live : p₁ ∈ Cs) (pad : touch f t ⊆ a) (rs : Resolved d i se H Z p₁)
    (new : nj ∈ Cⱼ) (le : pair nj pj ∈ Oⱼ) 
    (xt : x ∈ t) (u : pair j (image x Z) ∈ H)
    (yt : y ∈ t) (wt : w ∈ t) (v : pair j (image y w) ∈ f) :
    Two M Cⱼ Oⱼ Gⱼ Hⱼ t nj (image x Z) (image y w) ∧
    Two M Cⱼ Oⱼ Gⱼ Hⱼ t nj (image y w) (image x Z) := by
  have old := restrict_stage d se jm (oi.sub ji) (oi.1 _ ji) m₁
  let v' : (Qⱼ).Conditions := ⟨_,old⟩
  let r' : (Qⱼ).Conditions := ⟨_,new⟩
  have down : (Qⱼ).le r' v' := le
  have prev := rs _ _ rfl _ ji _ jk x xt u y yt w wt v
  have wz := field_pair.mp (field_pair.mp ((field_pair.mp low).2 _ v))
  have ne : Z ≠ w := fun e => mem_irrefl _ (e ▸ wz)
  have xy := lay.distinct xt u v wz (rigid d im se m₁) pa.2.1
    (fun _ l => ⟨_,live,mark.mpr l⟩)
  have wa := pad (touches v wt)
  have fr : Z ∉ a := fun l => mem_irrefl _ (under_vertex low (vertex.mpr l))
  have ga := ((first_iff hy).mp (pair_mem_prod.mp
    (pair_mem_prod.mp (Prefix.bounded d m₁)).1).2).2.2.2.2
  have same : Hit Cⱼ Oⱼ Gⱼ (pair x y) pj ↔ Hit Cⱼ Oⱼ Gⱼ (pair x y) nj :=
    ⟨hit_mono down,fun h => prev.resolve_right (fun e => e _ new le h)⟩
  have sign : pair Z w ∈ plant Z b ink ↔ Hit Cⱼ Oⱼ Gⱼ (pair x y) nj :=
    (plant_edge ga fr wa).1.trans (mem_sep.trans ((and_iff_right wa).trans
      ((prescribed W P hn ht hy d im B g₀ se oi lay m₁ m₂ m₃ s₂ s₃ l₂ l₃ low pa zt ot live ji xt yt wt u v).trans
        ((light_iff W P hn ht hy d im se oi ji jk m₁ xt yt).trans same))))
  exact compare_edges W P hn ht hy d (se ji) new xt yt (mem_insert _ _)
    (mem_insert_of_mem _ wa) (iff_of_false xy ne) (decided_mono down prev) sign

end MixedBV.Ground.Relative.Native.Signed.Fusion.Shade
end
