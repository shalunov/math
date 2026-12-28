import IU1712Adapter
/-! Same pair as matched_products. Unconditional semantic comparison of the two internal presentations, and the additional Boolean join at the explicit code inputs. No existence of an ordinary generic extension is asserted. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2700000
noncomputable section
universe u
namespace IU1712.Join
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code
variable {N L X Y Z D H K I E F T x y z a : ZFSet.{u}} {m : Arrow}
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  {r v : Cardinal.{u}} {l : Levels r}
local notation "Alg" => PosetRO P
local notation "Vtx" => DeltaCount.Stage r
local notation "Matrix" => BooleanSimpleGraph Alg Vtx
local notation "Base" => ord r.ord
local notation "Big" => ord (Cardinal.ord (succ r))
local notation "Ext" => extension S.forcing G
local notation "Raw" => Relative.Code S.forcing

variable (b : GroundZF S.M) (g : Generic S.forcing G)

def Three (r v : Cardinal.{u}) : Prop :=
  (∀ m, Adapter b g r v m) ∧ Values Ext r v ∧
  Relative.Minimum Ext .ordinary (ord r.ord) (ord (1 : Cardinal.{u}).ord) ∧
  Relative.Minimum Ext .forest (ord r.ord) (ord (1 : Cardinal.{u}).ord) ∧
  Relative.Minimum Ext .valency (ord r.ord) (ord v.ord)

theorem three (side : Side P r v) (hr : 1 < r) (ac : OrdinalChoice S.M)
    (ho : omega ∈ Ext) (hl : Base ∈ S.M) (data : ∀ m, Data g l m v) :
    Three b g r v := by
  have h := fun m => adapter b g side hr ac ho hl (data m)
  exact ⟨h,⟨(h .ordinary).least.2.1,(h .forest).least.2.1,(h .valency).least.2.1⟩,
    (h .ordinary).least.1,(h .forest).least.1,(h .valency).least.1⟩

/-- These conclusions all use the same extension and filter. The
arbitrary-family, winning-name and collection conclusions need no
Boolean plan production or internal cardinal arithmetic. -/
def Transfer (r v : Cardinal.{u}) : Prop :=
  Actual S g ∧ Semantics S b g ∧
  ∀ L ∈ S.M, OrdinalChoice S.M → omega ∈ Ext →
    Collect Ext L ∧
    (∀ m I, I ∈ Ext → (PublicCover m Ext L I ↔ Code.RosterCovers m Ext omega L I)) ∧
    (∀ m (x i : Raw), x.get G = L →
      (Named b G m x i ↔ Code.RosterCovers m Ext omega L (i.get G))) ∧
    (L = ord r.ord → ∀ l : Levels r,
      (∀ m, Data g l m v → Adapter b g r v m) ∧
      ((∀ m, Data g l m v) → Three b g r v))

theorem transfer (side : Side P r v) (hr : 1 < r) : Transfer b g r v := by
  refine ⟨actual S b.basic g,semantics S b g,?_⟩
  intro L hl ac ho
  have fr := finiteFrame b.basic g ho
  refine ⟨genericCollect b g ac hl,fun m _ hi => genericFamilies b g ac fr m hl hi,?_,?_⟩
  · intro m x i e
    rw [namedIff b g,e]
    exact genericFamilies b g ac fr m hl (i.mem G)
  · rintro rfl l
    exact ⟨fun _ d => adapter b g side hr ac ho hl d,three b g side hr ac ho hl⟩

def Joined {r : Cardinal.{u}} (A : GroundScale r 0) (d : ∀ i, Factor (A.ν i))
    (v : Cardinal.{u}) : Prop :=
  ∀ (M : ZFSet.{u}) (h : Contains (ProductOrder d) M) (b : GroundZF M),
    ∀ (G : Set (stage h).forcing.Conditions) (g : Generic (stage h).forcing G),
      Transfer b g r v ∧ ∀ i, Gap (ProductOrder d) (stage h) g (A.ν i) ∧
        ¬ PowerSize (extension (stage h).forcing G) (ord (A.ν i).ord)
          (ord (succ (succ (A.ν i))).ord)

theorem joined {A : GroundScale r 0} {d : ∀ i, Factor (A.ν i)}
    (gch : ∀ t : Cardinal.{u}, ℵ₀ ≤ t → (2 : Cardinal) ^ t = succ t)
    (hr : 1 < r) (side : Side (ProductOrder d) r v) (h : OnGround A d v) : Joined A d v := by
  intro M hM b G g
  obtain ⟨t,gap⟩ := h M hM b.basic G g
  exact ⟨transfer b g side hr,fun i => ⟨gap i,incompatible_power b g
    (gch _ (A.regular i).aleph0_le) (t.1.ground (site_eta d hM i))⟩⟩

theorem matched_adapters
    (gch : ∀ t : Cardinal.{u}, ℵ₀ ≤ t → (2 : Cardinal) ^ t = succ t)
    (hr : r.IsSingular) (α : Ordinal.{u}) (e : ℵ_ α = r) (small : α.card + ℵ₀ < r) :
    ∃ A : GroundScale r 0, ∃ d₀ d₁ : ∀ i, Factor (A.ν i),
      OnSites A ∅ gch d₀ ∧ OnSites A Set.univ gch d₁ ∧
      (∀ t, ℵ₀ ≤ t → Signed (ProductOrder d₀) t (continuum A t) ∧
        Signed (ProductOrder d₁) t (continuum A t)) ∧
      CofinalFailure r (ProductOrder d₀) (ProductOrder d₁) ∧
      Side (ProductOrder d₀) r 1 ∧ Side (ProductOrder d₁) r (succ r) ∧
      (∀ l : Levels r,
        (∃ Y : Name (PosetRO (ProductOrder d₀)), ValReceiver l Y) ∧
        NamedValLower (ProductOrder d₁) l) ∧
      Joined A d₀ 1 ∧ Joined A d₁ (succ r) := by
  obtain ⟨A,d₀,d₁,s₀,s₁,agree,failure,left,right,guests,h₀,h₁⟩ :=
    products_with_adapter gch hr α e small
  have big : 1 < r := one_lt_aleph0.trans
    ((show ℵ₀ ≤ α.card + ℵ₀ from le_add_self).trans_lt small)
  exact ⟨A,d₀,d₁,s₀,s₁,agree,failure,left,right,guests,
    joined gch big left h₀,joined gch big right h₁⟩

end IU1712.Join
end
