import Freeze1639

/-! Transfer of arbitrary named colors to the product completion. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle
variable {P Q : Type} [Preorder P] [Preorder Q] {X Y : Type}

variable {B D : Type} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra D]

def imageIndex (e : CompleteLatticeHom B D) (t : Index B X) : Index D X :=
  ⟨fun x => e (t.piece x),by rw [← map_iSup,t.total,map_top],
    fun _ _ h => (t.apart h).map e⟩

theorem split_at (t : Index B X) {b c : B} (h : ∀ x, b ⊓ t.piece x ≤ c) : b ≤ c := by
  simpa only [← inf_iSup_eq,t.total,inf_top_eq] using iSup_le h

theorem reverse_index {t u : Index B X} {b : B} (h : ∀ x, b ⊓ t.piece x ≤ u.piece x)
    (x : X) : b ⊓ u.piece x ≤ t.piece x := by
  apply split_at t
  intro y
  by_cases e : x = y
  · exact e ▸ inf_le_right
  apply le_trans _ (bot_le : ⊥ ≤ t.piece x)
  exact (le_inf (inf_le_left.trans inf_le_right) ((inf_le_inf_right _
    inf_le_left).trans (h y))).trans (disjoint_iff_inf_le.mp (u.apart e))

theorem encode [Nonempty Y] (cl : SparseSpectrum.ClosedBelow ℵ₁ P) (cc : Ccc Q)
    (d : Y → Index (PosetRO Q) X) (hd : Function.Surjective d)
    (t : Index (PosetRO (P × Q)) X) :
    ∃ a : Index (PosetRO P) Y, ∀ y x, fstB P Q (a.piece y) ⊓ t.piece x ≤
      sndB P Q ((d y).piece x) := by
  let A (y : Y) := {p : P // ∀ x, fstB P Q (condition p) ⊓
    sndB P Q ((d y).piece x) ≤ t.piece x}
  let F (y : Y) := ⨆ p : A y, condition p.val
  have ht : ⊤ ≤ ⨆ y, F y := by
    apply le_of_positive_dense
    intro p _
    obtain ⟨a,ha,u,hu⟩ := local_read cl cc t p
    obtain ⟨y,rfl⟩ := hd u
    have hy : condition a ≤ F y := le_iSup (fun p : A y => condition p.val) ⟨a,hu⟩
    exact ⟨a,ha,(condition_le_iff _ _).mp (hy.trans (le_iSup F y))⟩
  obtain ⟨a,ha⟩ := Index.select F ht
  refine ⟨a,fun y => reverse_index (t := imageIndex (sndB P Q) (d y)) (u := t) ?_⟩
  intro x
  have he := OrderHomClass.mono (fstB P Q) ((top_inf_eq _).ge.trans (ha y))
  apply (inf_le_inf_right _ he).trans
  unfold F
  rw [map_iSup,iSup_inf_eq]
  exact iSup_le fun p => p.property x

theorem square_product [Nonempty X] (cl : SparseSpectrum.ClosedBelow ℵ₁ P) (cc : Ccc Q)
    (s : ColorSquare P X X) (d : X ≃ Index (PosetRO Q) X) :
    ColorSquare (P × Q) X X := by
  obtain ⟨F,hF⟩ := s
  let h := fstB P Q
  let k := sndB P Q
  let H (i j : X) := (imageIndex h (F i j)).mix (fun a => imageIndex k (d a))
  refine ⟨H,fun t => ?_⟩
  choose T ht using fun x y => encode cl cc d d.surjective (t x y)
  obtain ⟨f,g,hfg⟩ := hF T
  refine ⟨fun x => imageIndex h (f x),fun y => imageIndex h (g y),fun x y i j a => ?_⟩
  apply split_at (imageIndex h (T x y))
  intro b
  apply le_iSup_of_le b
  have h1 := OrderHomClass.mono h (hfg x y i j b)
  rw [map_inf,map_inf] at h1
  exact le_inf ((inf_le_inf_right _ inf_le_left).trans h1)
    ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (ht x y b a))

def Streams (κ : Cardinal.{0}) (B : Type) [CompleteBooleanAlgebra B] : Prop :=
  ∃ f : Slot κ → ℕ → Index B (Slot κ), ∀ t : ℕ → Index B (Slot κ),
    ⊤ ≤ ⨆ i, ⨅ n, ⨆ a, (t n).piece a ⊓ (f i n).piece a

theorem streams_product {κ : Cardinal.{0}} (cl : SparseSpectrum.ClosedBelow ℵ₁ P)
    (cc : Ccc Q) (hk : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ)
    (d : Slot κ ≃ Index (PosetRO Q) (Slot κ)) : Streams κ (PosetRO (P × Q)) := by
  let : Nonempty (Slot κ) := ⟨zeroSlot hk⟩
  have hs : #(ℕ → Slot κ) = #(Slot κ) := by
    rw [mk_arrow,mk_nat,show #(Slot κ) = κ from mk_ord_toType _,lift_id,lift_id,hp]
  obtain ⟨e⟩ := Cardinal.eq.mp hs
  refine ⟨fun i n => imageIndex (sndB P Q) (d (e.symm i n)),fun t => ?_⟩
  choose a ha using fun n => encode cl cc d d.surjective (t n)
  obtain ⟨u,hu⟩ := short_choice cl a
  rw [← (imageIndex (fstB P Q) u).total]
  refine iSup_le fun z => le_iSup_of_le (e z) ?_
  simp only [e.symm_apply_apply]
  apply le_iInf
  intro n
  apply split_at (t n)
  intro x
  exact le_iSup_of_le x (le_inf inf_le_right
    ((inf_le_inf_right _ (OrderHomClass.mono (fstB P Q) (hu z n))).trans (ha n _ x)))

end IU1639.NamedGroup.Successive
