import MBV.FilEnum
import MBV.FilDegree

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
local notation "I" => CardTail ρ k true

def starPos (hr : ℵ₀ ≤ ρ) (d : DegCode ρ) (i : DeltaCount.Stage (degValue d)) : V :=
  Ordinal.ToType.mk ⟨i.toOrd.val,i.toOrd.property.trans (ord_lt_ord.mpr (deg_lt hr d))⟩

theorem starPos_rank (hr : ℵ₀ ≤ ρ) (d : DegCode ρ) (i : DeltaCount.Stage (degValue d)) :
    (starPos hr d i).toOrd.val = i.toOrd.val := by
  simp only [starPos,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]

theorem starPos_inj (hr : ℵ₀ ≤ ρ) (d : DegCode ρ) : Function.Injective (starPos hr d) := by
  intro i j h
  apply Ordinal.ToType.mk.symm.injective
  exact Subtype.ext ((starPos_rank hr d i).symm.trans ((congrArg (fun a : V => a.toOrd.val) h).trans
    (starPos_rank hr d j)))

abbrev starDegree (G : BooleanSimpleGraph B V) (x : V) (d : DegCode ρ) :=
  degreePart (G.bit x) (degValue d)

/-- The same port order for every cut. On each degree piece the occupied
slots form exactly the initial ordinal of that degree, without repetitions. -/
structure OrderedStars (G : BooleanSimpleGraph B V) (hr : ℵ₀ ≤ ρ) where
  port : V → V → V → B
  single : ∀ x a y z, y ≠ z → Disjoint (port x a y) (port x a z)
  once : ∀ x y a b, a ≠ b → Disjoint (port x a y) (port x b y)
  live : ∀ x a y, port x a y ≤ G.bit x y
  full : ∀ x d, ∀ i : DeltaCount.Stage (degValue d),
    starDegree G x d ≤ ⨆ y, port x (starPos hr d i) y
  range : ∀ x d y, starDegree G x d ⊓ G.bit x y ≤
    ⨆ i, port x (starPos hr d i) y
  last : ∀ x d (a : V) y, (degValue d).ord ≤ a.toOrd.val →
    Disjoint (starDegree G x d) (port x a y)

/-- Mix the exact enumerations over the least bound pieces. -/
theorem order_stars (hr : ℵ₀ ≤ ρ) (G : BooleanSimpleGraph B V) :
    Nonempty (OrderedStars G hr) := by
  classical
  choose F single once row col using fun (x : V) (d : DegCode ρ) =>
    exact_enumeration (D := G.bit x) (r := degValue d) (c := starDegree G x d)
      inf_le_left (degreePart_least (G.bit x) (degValue d))
  let R (x : V) (d : DegCode ρ) (a y : V) :=
    ⨆ i : {i // starPos hr d i = a}, F x d i.val y
  let port (x a y : V) := ⨆ d, R x d a y
  have sub (x d a y) : R x d a y ≤ starDegree G x d ⊓ G.bit x y := by
    rw [← col x d y]
    exact iSup_le fun i => le_iSup (fun j => F x d j y) i.val
  have join (x d i y) : F x d i y ≤ port x (starPos hr d i) y :=
    le_iSup_of_le d (le_iSup_of_le (⟨i,rfl⟩ : {j // starPos hr d j = starPos hr d i}) le_rfl)
  have off (x d e a b y z) (ne : d ≠ e) : R x d a y ⊓ R x e b z ≤ ⊥ :=
    (inf_le_inf ((sub x d a y).trans inf_le_left) ((sub x e b z).trans inf_le_left)).trans
      (disjoint_iff_inf_le.mp (degreePart_disjoint _ _ _ ne))
  refine ⟨port,?_,?_,fun x a y => iSup_le fun d => (sub x d a y).trans inf_le_right,?_,?_,?_⟩
  · intro x a y z ne
    apply disjoint_iff_inf_le.mpr
    unfold port
    rw [iSup_inf_eq]
    refine iSup_le fun d => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun e => ?_
    rcases eq_or_ne d e with rfl | h
    · unfold R
      rw [iSup_inf_eq]
      refine iSup_le fun i => ?_
      rw [inf_iSup_eq]
      refine iSup_le fun j => ?_
      rw [starPos_inj hr d (i.property.trans j.property.symm)]
      exact disjoint_iff_inf_le.mp (single x d _ _ _ ne)
    exact off x d e _ _ _ _ h
  · intro x y a b ne
    apply disjoint_iff_inf_le.mpr
    unfold port
    rw [iSup_inf_eq]
    refine iSup_le fun d => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun e => ?_
    rcases eq_or_ne d e with rfl | h
    · unfold R
      rw [iSup_inf_eq]
      refine iSup_le fun i => ?_
      rw [inf_iSup_eq]
      refine iSup_le fun j => ?_
      exact disjoint_iff_inf_le.mp (once x d y i.val j.val fun h =>
        ne (i.property.symm.trans ((congrArg (starPos hr d) h).trans j.property)))
    exact off x d e _ _ _ _ h
  · intro x d i
    exact (row x d i).ge.trans (iSup_mono (join x d i))
  · intro x d y
    exact (col x d y).ge.trans (iSup_mono fun i => join x d i y)
  · intro x d a y ha
    apply disjoint_iff_inf_le.mpr
    unfold port
    rw [inf_iSup_eq]
    refine iSup_le fun e => ?_
    rcases eq_or_ne e d with rfl | h
    · unfold R
      rw [inf_iSup_eq]
      refine iSup_le fun i => ?_
      have lt := (starPos_rank hr e i.val).trans_lt i.val.toOrd.property
      rw [i.property] at lt
      exact (ha.not_gt lt).elim
    exact (inf_le_inf le_rfl ((sub x e a y).trans inf_le_left)).trans
      (disjoint_iff_inf_le.mp (degreePart_disjoint _ _ _ h.symm))

#print axioms starPos_rank
#print axioms starPos_inj
#print axioms order_stars
end MixedBV
end
