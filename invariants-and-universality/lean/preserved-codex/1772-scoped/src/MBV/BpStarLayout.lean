import MBV.BpFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 450000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {ρ : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "I" => Index ρ
namespace StarCover

abbrev Side (ρ : Cardinal.{u}) := Index ρ ⊕ DeltaCount.Stage ρ
abbrev Points (ρ : Cardinal.{u}) := Bool × Side ρ

theorem size (hr : ρ.IsSingular) : #(Points ρ) = ρ := by
  have hs : #(Side ρ) = ρ := by
    unfold Side
    rw [mk_sum,Cardinal.lift_id,Cardinal.lift_id,show #V = ρ from mk_ord_toType _]
    exact Cardinal.add_eq_right hr.aleph0_le ((mk_ord_toType _).trans_le hr.cof_ord_lt.le)
  apply le_antisymm
  · unfold Points
    rw [mk_prod,Cardinal.lift_uzero,hs]
    exact (mul_le_mul' ((Cardinal.lift_le_aleph0.mpr mk_le_aleph0).trans hr.aleph0_le) le_rfl).trans_eq
      ((mul_eq_max hr.aleph0_le hr.aleph0_le).trans (max_self _))
  · exact hs.symm.trans_le (mk_le_of_injective
      (show Function.Injective (fun s : Side ρ => (false,s)) from fun _ _ e => (Prod.mk.inj e).2))

variable (l : Levels ρ) (Y : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ))

/-- Each side contains the original vertices and one anchor per level.
The ordinary cross edges are exactly those of the original graph. -/
def between : Side ρ → Side ρ → B
  | .inl _, .inl _ => ⊤
  | .inl i, .inr y => if l.rank y ≤ i then ⊤ else ⊥
  | .inr x, .inl i => if l.rank x ≤ i then ⊤ else ⊥
  | .inr x, .inr y => Y.bit x y

def raw : BooleanSimpleGraph B (Points ρ) where
  bit x y := if x.1 = y.1 then ⊥ else between l Y x.2 y.2
  symm := by
    rintro ⟨a,x⟩ ⟨b,y⟩
    change (if a = b then ⊥ else between l Y x y) = if b = a then ⊥ else between l Y y x
    rcases eq_or_ne a b with rfl|h
    · simp
    rw [ite_eq_right h,ite_eq_right h.symm]
    cases x <;> cases y <;> simp only [between]
    rw [Y.symm]
  loopless _ := ite_eq_left rfl

variable (e : Points ρ ≃ DeltaCount.Stage ρ)

def graph : BooleanSimpleGraph B V := (raw l Y).relabel e.symm

theorem edge (c d : Bool) (s t : Side ρ) :
    (graph l Y e).bit (e (c,s)) (e (d,t)) = if c = d then ⊥ else between l Y s t := by
  change (raw l Y).bit (e.symm (e (c,s))) (e.symm (e (d,t))) = _
  rw [e.symm_apply_apply,e.symm_apply_apply]
  rfl

def level : Side ρ → I
  | .inl i => i
  | .inr x => l.rank x

theorem up (c : Bool) (s : Side ρ) (i : I) (h : level l s ≤ i) :
    (graph l Y e).bit (e (c,s)) (e (!c,.inl i)) = ⊤ := by
  rw [edge,ite_eq_right (by cases c <;> decide)]
  cases s with
  | inl j => rfl
  | inr x => exact ite_eq_left h

/-- Two vertices on a side share the opposite anchor at the higher level.
The two copies of any one original point form a missing cross edge. -/
def layout (z : V) : BipLayout (graph l Y e) where
  side x := (e.symm x).1
  split := by
    intro x y h
    obtain ⟨⟨c,s⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨d,t⟩,rfl⟩ := e.surjective y
    simp only [e.symm_apply_apply] at h
    rw [edge,ite_eq_left h]
  common := by
    intro x y h
    obtain ⟨⟨c,s⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨d,t⟩,rfl⟩ := e.surjective y
    simp only [e.symm_apply_apply] at h
    subst d
    exact ⟨e (!c,.inl (max (level l s) (level l t))),
      up l Y e c s _ (le_max_left _ _),up l Y e c t _ (le_max_right _ _)⟩
  far := by
    refine ⟨e (false,.inr z),e (true,.inr z),by simp,?_⟩
    rw [edge,ite_eq_right (by decide)]
    exact Y.loopless z

#print axioms size
#print axioms edge
#print axioms up
#print axioms layout
end StarCover
end MixedBV
end
