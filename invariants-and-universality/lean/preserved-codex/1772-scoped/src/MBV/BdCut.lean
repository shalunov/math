import MBV.BdNames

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
def smallPort (a : A) : V :=
  Ordinal.ToType.mk ⟨a.toOrd.val,a.toOrd.property.trans (ord_lt_ord.mpr lt)⟩

theorem smallPort_rank (a : A) : (smallPort lt a).toOrd.val = a.toOrd.val := by
  simp only [smallPort,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]

theorem smallPort_inj : Function.Injective (smallPort lt) := by
  intro a b e
  apply Ordinal.ToType.mk.symm.injective
  exact Subtype.ext ((smallPort_rank lt a).symm.trans ((congrArg (fun v : V => v.toOrd.val) e).trans
    (smallPort_rank lt b)))

theorem smallPort_hit (d : D) (h : degValue d ≤ θ) (k : S (degValue d)) :
    ∃ a, smallPort lt a = starPos hr d k := by
  let a : A := Ordinal.ToType.mk ⟨k.toOrd.val,k.toOrd.property.trans_le (ord_le_ord.mpr h)⟩
  refine ⟨a,?_⟩
  apply Ordinal.ToType.mk.symm.injective
  apply Subtype.ext
  change (smallPort lt a).toOrd.val = (starPos hr d k).toOrd.val
  rw [smallPort_rank,starPos_rank]
  simp only [a,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]

def low (θ : Cardinal.{u}) (G : BooleanSimpleGraph (PosetRO P) (S ρ)) (x : V) : B :=
  ⨆ d : {d : D // degValue d ≤ θ}, starDegree G x d.val

def inside (x : V) (a : A) (y : V) : B :=
  low θ G x ⊓ r.down x y ⊓ O.port x (smallPort lt a) y

/-- The marked body reads every port through the cut, and records the
full degree of each exposed exit. The low-slot flags omit the parent. -/
def chart : List A → V → Field ρ θ → B :=
  List.rec (fun x => Sum.elim (starDegree G x)
    (fun a => ⨆ y, inside lt r O x a y))
    (fun a _ prev x h => ⨆ y, inside lt r O x a y ⊓ prev y h)

def table (x : V) : Table P ρ θ := fun w => chart lt r O w x

def query (i : V) : Table P ρ θ := fun w => M.data (L.tag i) ((L.path i).reverse ++ w)

def mark (x i : V) : B :=
  ⨅ w, ⨅ h, (table lt r O x w h ⇨ query L M i w h) ⊓ (query L M i w h ⇨ table lt r O x w h)

theorem mark_iff {c : B} {x i : V} : c ≤ mark lt r O L M x i ↔
    ∀ w h, c ⊓ table lt r O x w h = c ⊓ query L M i w h := by
  constructor
  · intro hc w h
    have e := (hc.trans (iInf_le _ w)).trans (iInf_le _ h)
    exact (le_inf inf_le_left (le_himp_iff.mp (e.trans inf_le_left))).antisymm
      (le_inf inf_le_left (le_himp_iff.mp (e.trans inf_le_right)))
  intro e
  exact le_iInf fun w => le_iInf fun h =>
    le_inf (le_himp_iff.mpr ((e w h).le.trans inf_le_right))
      (le_himp_iff.mpr ((e w h).ge.trans inf_le_right))

#print axioms smallPort_inj
#print axioms smallPort_hit
end Wood
end MixedBV
end
