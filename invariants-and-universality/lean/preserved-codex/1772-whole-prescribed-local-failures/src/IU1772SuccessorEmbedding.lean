import IU1772SuccessorSimple
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Successor
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable (W : Space M) (P : InternalForcing M) (hn : n ∈ M) (ht : t ∈ M)
    (hy : Pow M (prod t t) Y)
local notation "Q₀" => firstOrder W hn ht hy
local notation "A₀" => together W P Q₀
local notation "C₀" => InternalForcing.carrier A₀
local notation "O₀" => InternalForcing.orderCode A₀
variable (d : Iteration (together W P (firstOrder W hn ht hy)) n t e R B₀ V Γ) (je : j ∈ e) (jk : pair j K ∈ B₀)
local notation "J₀" => Space.down W (Iteration.em d) je
local notation "Q₁" => Prefix.stage d J₀
local notation "C₁" => InternalForcing.carrier Q₁
local notation "O₁" => InternalForcing.orderCode Q₁
local notation "F₁" => guest M t C₁ K
local notation "H₁" => pull M (prod t t) C₁ (host M t C₀)
local notation "U₁" => wire M (prod t t) C₁ R j
local notation "D₂" => inputAt d je jk
local notation "N₂" => Inputs.next D₂
local notation "X₂" => InternalForcing.carrier N₂
local notation "Y₂" => InternalForcing.orderCode N₂

local notation "b₀" => pair p (pair a f)
local notation "v₀" => pair b₀ u
local notation "L₀" => lifted W P Q₀ n t
local notation "Q₃" => Prefix.stage d (Iteration.em d)
local notation "C₃" => InternalForcing.carrier Q₃
local notation "T₃" => pull M (prod t t) C₃ (host M t C₀)

include jk in
theorem embedded (B : GroundZF M) (hd : D ∈ M) (dn : D ∈ n) (hi : i ∈ D)
    (ot : OrdinalSet t) (pos : Positions M n t X) (idx : Indexed M C₁) (closed : ClosedAt Q₁ n)
    (N : Code P) (eq : U₁ = pull M (prod t t) C₁ (L₀ (heights P B ht N)))
    (succ : ∀ G : Set P.Conditions, Generic P G → Successors (extension P G) t (N.get G))
    {H U : Code Q₃} (r : ReadsTable Q₃ T₃ H)
    (ur : ∀ G : Set (Q₃).Conditions, Generic Q₃ G → U.get G = openGraph t (H.get G)) :
    ∃ Ng A : Code Q₃, ReadsTable Q₃ F₁ Ng ∧
      ∀ G : Set (Q₃).Conditions, Generic Q₃ G →
        let G₁ := Prefix.trace Q₁ Q₃ G
        let Ga := baseFilter A₀ Q₃ G
        Generic Q₁ G₁ ∧ baseFilter A₀ Q₁ G₁ = Ga ∧
        Simple t (openGraph t (Ng.get G)) ∧
        (∀ x ∈ t, ∀ y ∈ t, x ∈ y → (pair x y ∈ Ng.get G ↔
          ∃ p ∈ G₁, pair (pair x y) p.val ∈ K)) ∧
        Relative.Induced (extension Q₃ G) t (openGraph t (Ng.get G)) t (U.get G) (A.get G) := by
  obtain ⟨_,g,h,_,gr,hr,read⟩ := read_pair W B P Q₀ ht hn d je jk N eq
  obtain ⟨Z,_,z,m⟩ := full_map W P hn ht hy d je jk B hd dn hi ot pos idx closed N eq succ gr hr
  have km := (books_iff.mp (pair_mem_prod.mp (d.schedule.1.1 jk)).2).2.1
  obtain ⟨Ng,k,l⟩ := lifted_request d je B km gr
  obtain ⟨T,w⟩ := lifted_marks d je jk B z
  obtain ⟨A,ar⟩ := map_name Q₃ B ht T
  refine ⟨Ng,A,k,?_⟩
  intro G gen G₁ Ga
  have v := sliced_generic d je jk gen
  obtain ⟨a,_,_,u,i,b⟩ := m _ v
  have y := same_prefix d je jk dn gen
  rw [y] at a b
  obtain ⟨_,_,rg,rk,_⟩ := read _ a
  rw [l G gen,ar G gen,w G gen,ur G gen,host_equal d je r hr gen,← u]
  exact ⟨a,same_base d je gen,open_simple rg.2.2,rk,
    open_embed i (fun _ _ _ _ p q => (b _ _ _ _ p q).1)⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Successor
end
