import MBV.BdSendCover
import MBV.BdRoute
import MBV.BdMark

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

/-- Route each root to its own word with the selected initial label,
and each downward edge to the child prescribed by its port and label. -/
theorem send {l : Levels ρ} (cap : Capped l G) :
    ∃ f : V → V → B,
      (∀ x, (⨆ i, f x i) = ⊤) ∧
      (∀ x i j, i ≠ j → Disjoint (f x i) (f x j)) ∧
      (∀ x y i, x ≠ y → Disjoint (f x i) (f y i)) ∧
      (∀ x i, f x i ≤ mark lt r O L M x i) ∧
      (∀ x i, L.par i ≠ i → f x i ≤ ⨆ y, f y (L.par i) ⊓ r.down y x) ∧
      (∀ x i y b, f x i ⊓ branch lt r O M x y b ≤ f y (L.child i b)) := by
  let start (x i : V) :=
    ⨆ t : {t // L.base x t = i}, r.root x ⊓ selected lt r O M x t.val
  let step (x i y j : V) :=
    ⨆ b : {b // L.child i b = j}, mark lt r O L M x i ⊓ branch lt r O M x y b.val
  have data : RouteData r L.par (mark lt r O L M) start step := by
    constructor
    · intro x
      have full : (⨆ t, selected lt r O M x t) = ⊤ := M.all _
      rw [← inf_top_eq (r.root x),← full,inf_iSup_eq]
      apply iSup_le
      intro t
      exact le_iSup_of_le (L.base x t)
        (le_iSup_of_le (⟨t,rfl⟩ : {u // L.base x u = L.base x t}) le_rfl)
    · intro x i
      apply iSup_le
      rintro ⟨t,rfl⟩
      exact inf_le_inf le_rfl (selected_mark lt r O L M x _ t (L.beginAt x t))
    · intro x i nz
      by_contra ne
      apply nz
      apply bot_unique
      apply iSup_le
      rintro ⟨t,rfl⟩
      exact (ne (L.first _ _)).elim
    · intro x i j ne
      unfold start
      rw [disjoint_iff_inf_le,iSup_inf_eq]
      apply iSup_le
      intro t
      rw [inf_iSup_eq]
      apply iSup_le
      intro u
      have nt : t.val ≠ u.val := fun h =>
        ne (t.property.symm.trans ((congrArg (L.base x) h).trans u.property))
      exact disjoint_iff_inf_le.mp
        ((M.once (table lt r O x) t.val u.val nt).mono inf_le_right inf_le_right)
    · intro x y i ne
      unfold start
      rw [disjoint_iff_inf_le,iSup_inf_eq]
      apply iSup_le
      intro t
      rw [inf_iSup_eq]
      apply iSup_le
      intro u
      exact (ne (L.baseInj x t.val y u.val (t.property.trans u.property.symm)).1).elim
    · intro x i y
      apply (inf_le_inf_left _ (branch_cover lt r O M cap x y)).trans
      rw [inf_iSup_eq]
      apply iSup_le
      intro b
      exact le_iSup_of_le (L.child i b)
        (le_iSup_of_le (⟨b,rfl⟩ : {c // L.child i c = L.child i b}) le_rfl)
    · intro x i y j
      apply iSup_le
      rintro ⟨b,rfl⟩
      exact le_inf (inf_le_right.trans (branch_live lt r O M x y b))
        (branch_mark lt r O L M x i y b)
    · intro x i y j nz
      by_contra none
      apply nz
      apply bot_unique
      apply iSup_le
      rintro ⟨b,rfl⟩
      exact (none ⟨L.prev i b,L.ne i b⟩).elim
    · intro x i y j k ne
      unfold step
      rw [disjoint_iff_inf_le,iSup_inf_eq]
      apply iSup_le
      intro b
      rw [inf_iSup_eq]
      apply iSup_le
      intro c
      have diff : b.val ≠ c.val := fun h =>
        ne (b.property.symm.trans ((congrArg (L.child i) h).trans c.property))
      exact disjoint_iff_inf_le.mp
        ((branch_single lt r O M x y b.val c.val diff).mono inf_le_right inf_le_right)
    · intro x i y z j ne
      unfold step
      rw [disjoint_iff_inf_le,iSup_inf_eq]
      apply iSup_le
      intro b
      rw [inf_iSup_eq]
      apply iSup_le
      intro c
      rw [L.childInj i (c.property.trans b.property.symm)]
      exact disjoint_iff_inf_le.mp
        ((branch_inj lt r O M x y z b.val ne).mono inf_le_right inf_le_right)
  obtain ⟨R⟩ := route L.ht L.lower data
  refine ⟨R.f,R.total,R.single,R.inj,R.on,R.closed,?_⟩
  intro x i y b
  have down := inf_le_inf_left (R.f x i) (branch_live lt r O M x y b)
  apply (le_inf inf_le_right (down.trans (R.send x i y))).trans
  rw [inf_iSup_eq]
  apply iSup_le
  intro j
  unfold step
  rw [inf_iSup_eq,inf_iSup_eq]
  apply iSup_le
  intro c
  rcases eq_or_ne b c.val with eq|ne
  · rw [(congrArg (L.child i) eq).trans c.property]
    exact inf_le_right.trans inf_le_left
  exact (disjoint_iff_inf_le.mp ((branch_single lt r O M x y b c.val ne).mono
    le_rfl (inf_le_right.trans inf_le_right))).trans bot_le

#check send
#print axioms send
end Wood
end MixedBV
end
