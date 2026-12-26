import MBV.FilCopies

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
variable {W : Type u} {θ : Cardinal.{u}} {H : FirstHost P ρ k W}
open scoped Classical
namespace ListBook
local notation "S" => DeltaCount.Stage
local notation "U" => Copies ρ k W
variable (K : ∀ i : CardTail ρ k true, ListBook H θ i)

theorem roster_size (hi : ℵ₀ ≤ ρ) (hk : k ≤ ρ) (A : FirstHost P ρ k W) :
    #(Copies ρ k W) ≤ ρ := by
  have all : {x | A.lvl x ≤ ρ} = Set.univ :=
    Set.eq_univ_of_forall fun x => (A.node x).property.2.1.le
  have size : #W ≤ ρ := by
    have hb := A.small ρ hk
    rw [all,mk_univ] at hb
    exact hb
  have sq := (mul_eq_max hi hi).trans (max_self ρ)
  have ni : #I ≤ ρ := (mk_subtype_le _).trans_eq (mk_ord_toType _)
  unfold Copies
  rw [mk_sigma]
  apply (Cardinal.sum_le_mk_mul_iSup _).trans
  refine (mul_le_mul' ni (ciSup_le' ?_)).trans_eq sq
  intro i
  simp only [mk_prod,Cardinal.lift_id,mk_ord_toType]
  exact (mul_le_mul' size i.property.2.1.le).trans_eq sq

/-- The active copies through any level b have total size at most b.
The degree labels and chart histories were already counted in W. -/
theorem copy_size {b : Cardinal.{u}} (hk : k ≤ b) (hi : ℵ₀ ≤ b) (hs : #I ≤ b)
    (A : FirstHost P ρ k W) :
    #{v : U | A.node v.2.1 = v.1 ∧ entry v.1 ≤ b} ≤ b := by
  let C := {v : U // A.node v.2.1 = v.1 ∧ entry v.1 ≤ b}
  let X := {x // A.lvl x ≤ b}
  let L := {i : I // entry i ≤ b}
  let R := Σ i : L, X × S (entry i.val)
  let f (v : C) : R :=
    ⟨⟨v.val.1,v.property.2⟩,
      ⟨v.val.2.1,(congrArg entry v.property.1).trans_le v.property.2⟩,v.val.2.2⟩
  let forget (r : R) : U := ⟨r.1.val,r.2.1.val,r.2.2⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg forget e)
  apply (mk_le_of_injective inj).trans
  have sq := (mul_eq_max hi hi).trans (max_self b)
  have hl : #L ≤ b := (mk_subtype_le _).trans hs
  unfold R
  rw [mk_sigma]
  apply (Cardinal.sum_le_mk_mul_iSup _).trans
  refine (mul_le_mul' hl (ciSup_le' ?_)).trans_eq sq
  intro i
  simp only [mk_prod,Cardinal.lift_id,mk_ord_toType]
  exact (mul_le_mul' (A.small b hk) i.property).trans_eq sq

/-- Transfer a slot bound through a projection with disjoint fibers
on the events where the corresponding target vertices occur. -/
theorem projected_bound {X Y : Type u} {r : Cardinal.{u}} {D : X → B} {D' : Y → B}
    (π : X → Y) (c : B) (hs : upperDegree D' (S r) = ⊤)
    (sub : ∀ x, c ⊓ D x ≤ D' (π x))
    (sep : ∀ x y, x ≠ y → π x = π y → Disjoint (D x) (D y)) :
    c ≤ upperDegree D (S r) := by
  let t := ports D' (S r)
  let g (i : S r) (x : X) := D x ⊓ t.atSlot i (π x)
  have one (i x y) (hne : x ≠ y) : Disjoint (g i x) (g i y) := by
    rcases eq_or_ne (π x) (π y) with eq|ne
    · exact (sep x y hne eq).mono inf_le_left inf_le_left
    exact (t.single i _ _ ne).mono inf_le_right inf_le_right
  have read (x : X) : c ⊓ D x ≤ ⨆ i, g i x := by
    unfold g
    rw [← inf_iSup_eq,t.exactList,hs,top_inf_eq]
    exact le_inf inf_le_right (sub x)
  exact le_iSup (fun a : LocalList D (S r) => a.piece) ⟨c,g,one,read⟩

theorem raw_high (hi : ℵ₀ ≤ k) (hs : #I ≤ k) (v : U)
    (hv : entry v.1 ≤ H.val v.2.1) :
    upperDegree ((raw K).bit v) (S (H.val v.2.1)) = ⊤ := by
  let d := H.val v.2.1
  have hd : k ≤ d := v.1.property.1.trans hv
  let X := {w : U | H.node w.2.1 = w.1 ∧ entry w.1 ≤ d}
  have size : #X ≤ #(S d) := (copy_size hd (hi.trans hd) (hs.trans hd) H).trans_eq
    (mk_ord_toType _).symm
  obtain ⟨e⟩ := (Cardinal.le_def X (S d)).mp size
  let f (j : S d) (w : U) : B := ⨆ _ : {u : X // u.val = w ∧ e u = j}, (⊤ : B)
  have one (j x y) (ne : x ≠ y) : Disjoint (f j x) (f j y) := by
    apply disjoint_iff_inf_le.mpr
    unfold f
    rw [iSup_inf_eq]
    refine iSup_le fun a => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun b => ?_
    exact (ne (a.property.1.symm.trans
      ((congrArg Subtype.val (e.injective (a.property.2.trans b.property.2.symm))).trans b.property.1))).elim
  have cov (w : U) : ⊤ ⊓ (raw K).bit v w ≤ ⨆ j, f j w := by
    by_cases h : (raw K).bit v w = ⊥
    · simp only [h,inf_bot_eq,bot_le]
    have le : entry w.1 ≤ d := by
      rcases le_or_gt (entry w.1) (entry v.1) with l|l
      · exact l.trans hv
      exact reaches K h l
    let a : X := ⟨w,(live_of_raw K h).2,le⟩
    exact le_iSup_of_le (e a) (le_iSup_of_le
      (⟨a,rfl,rfl⟩ : {u : X // u.val = w ∧ e u = e a}) le_top)
  exact top_unique (le_iSup (fun a : LocalList ((raw K).bit v) (S d) => a.piece)
    ⟨⊤,f,one,cov⟩)

#print axioms roster_size
#print axioms copy_size
#print axioms projected_bound
#print axioms raw_high
end ListBook
end MixedBV
end
