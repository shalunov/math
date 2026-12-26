import MBV.BdFilled
import MBV.BdRootProof
import MBV.BdLayout

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
open scoped Classical
namespace Wood
variable {θ : Cardinal.{u}}
local notation "S" => DeltaCount.Stage
local notation "T" => S (succ θ)
local notation "D" => DegCode ρ
local notation "A" => S θ

variable {G : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ)} {hr : ℵ₀ ≤ ρ}
    (lt : θ < ρ) (r : Rooted G) (O : OrderedStars G hr)
    (L : Layout ρ θ) (M : Bodies P ρ θ)
local notation "ok" => allow (hr := hr) L M
local notation "H" => host L ok
local notation "m" => mark lt r O L M
local notation "br" => branch lt r O M

include lt in
theorem receives (hi : ℵ₀ ≤ θ) {l : Levels ρ} (cap : Capped l G) (ac : Acyclic G ⊤) :
    ∃ f, Fits G H f := by
  obtain ⟨r⟩ := rooted ac
  obtain ⟨O⟩ := order_stars hr G
  obtain ⟨f,total,single,inj,on,closed,step⟩ := send lt r O L M cap
  have edge := rising_edges lt r O L M cap total on step
  have back : ∀ x i, L.par i ≠ i → f x i ≤ ⨆ y, f y (L.par i) ⊓ G.bit x y := by
    intro x i ne
    exact (closed x i ne).trans (iSup_mono fun y => inf_le_inf_left _
      (le_sup_right.trans_eq (r.edges x y).symm))
  obtain ⟨metric,adj⟩ := tree_metric L.par L.ht total single inj edge L.lower (host_tree L ok) back
  refine ⟨f,⟨⟨fun x => (total x).ge,?_,?_,?_⟩,?_⟩,metric⟩
  · intro x i j ne
    rw [top_inf_eq]
    exact disjoint_iff.mp (single x i j ne)
  · intro x y i ne
    rw [top_inf_eq]
    exact disjoint_iff.mp (inj x y i ne)
  · intro x y i j
    rw [top_inf_eq]
    exact adj x y i j
  intro x i
  rw [top_inf_eq]
  exact ambient lt r O L M on closed step hi cap single inj x i


/-- One capped acyclic matrix chosen before the guest and one name
family of size one, available throughout the product. -/
def OneForest (P : Type u) [Preorder P] (l : Levels ρ) : Prop :=
  ∃ Y : BooleanSimpleGraph (PosetRO P) V, Capped l Y ∧ Acyclic Y ⊤ ∧
    (∀ X, Capped l X → Acyclic X ⊤ → ∃ f, Fits X Y f) ∧
    ∀ d : PosetRO P, Cover l (ULift.{u} Unit) d

theorem one_forest (hi : ℵ₀ ≤ θ) (small : θ < ρ) (size : #(DegCode ρ) ≤ θ)
    (bank : Bank P θ (succ θ)) (l : Levels ρ) : OneForest P l := by
  obtain ⟨a⟩ := layout_exists hi small
  obtain ⟨b⟩ := bodies_exist hi size bank
  have inf := hi.trans small.le
  let X := host a (allow (hr := inf) a b)
  have capX : Capped l X := host_capped (hr := inf) a b l hi small
  have acX : Acyclic X ⊤ := host_acyclic a _
  have covers : ∀ Y, Capped l Y → Acyclic Y ⊤ → ∃ f, Fits Y X f :=
    fun _ cap ac => receives (hr := inf) small a b hi cap ac
  exact ⟨X,capX,acX,covers,single_cover capX acX covers⟩

#check receives
#print OneForest
#print axioms receives
#print axioms one_forest
end Wood
end MixedBV
end
