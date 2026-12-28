import IU1772CompactSlice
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
def Vert (q z : ZFSet.{u}) := Field q fun a _ => Field a fun _ b => Field b fun v _ => z ∈ v
def Mark (q z : ZFSet.{u}) := Field q fun _ f => z ∈ f

theorem vertex : Vert (pair (pair p (pair a b)) f) z ↔ z ∈ a :=
  field_pair.trans (field_pair.trans field_pair)

theorem mark : Mark (pair a f) z ↔ z ∈ f := field_pair

def ExactClosed (P : InternalForcing N) (n : ZFSet.{u}) :=
  ∀ I ∈ n, ∀ v : El I → P.Conditions, Encoded N (fun k => (v k).val) →
    (∀ i j, P.le (v i) (v j) ∨ P.le (v j) (v i)) → ∃ q, (∀ i, P.le q (v i)) ∧
      (∀ z, Vert q.val z ↔ ∃ i, Vert (v i).val z) ∧
      (∀ z, Mark q.val z ↔ ∃ i, Mark (v i).val z)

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
theorem exact_closed (s : i ⊆ e) (o : OrdinalSet i)
    (idx : Indexed M P.carrier) (pc : ClosedAt P n) (cc : ClosedAt Q₁ n) :
    ExactClosed S₁ n := by
  intro I hi v ev cmp
  have shape (k) : ∃ p : P.Conditions, ∃ a b f,
      (v k).val = pair (pair p.val (pair a b)) f := by
    obtain ⟨w,wm,f,_,l⟩ := mem_prod.mp (Prefix.bounded d
      ((is_live W P Q₀ d im B g₀ _).mp (v k).property).1)
    obtain ⟨p,hp,a,b,_,eq⟩ := decompose W P hn ht hy
      wm
    exact ⟨⟨_,hp⟩,a,b,f,by rw [l,eq]⟩
  choose π α β φ eq using shape
  let y (k) := pair (pair (π k).val (pair (α k) (β k))) (φ k)
  have m (k) : y k ∈ (S₁).carrier := by unfold y; rw [← eq k]; exact (v k).property
  have enc : Encoded Np y := by unfold y; rw [← funext eq]; exact ev
  have l (k r) : pair (y k) (y r) ∈ (S₁).orderCode ∨ pair (y r) (y k) ∈ (S₁).orderCode := by
    dsimp [y]
    rw [← eq k,← eq r]
    exact cmp k r
  obtain ⟨p,a,b,f,h,le,za,uf⟩ := slice_lower W P hn ht hy d im B g₀ π α β φ
    s o idx pc cc hi m enc l
  refine ⟨⟨_,h⟩,?_,?_,?_⟩
  · intro k
    unfold InternalForcing.le
    rw [eq k]
    exact le k
  · intro z
    exact vertex.trans ((za z).trans (exists_congr fun i => by rw [eq i,vertex]))
  intro z
  exact mark.trans ((uf z).trans (exists_congr fun i => by rw [eq i,mark]))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Compact
end
