import MBV.BdBranch

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 550000
noncomputable section
universe u
namespace MixedBV.Wood
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {ρ : Cardinal.{u}} {P : Type u} [Preorder P] {θ : Cardinal.{u}}
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "T" => DeltaCount.Stage (succ θ)
variable {G : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ)} {hr : ℵ₀ ≤ ρ}
    (lt : θ < ρ) (r : Rooted G) (O : OrderedStars G hr)
    (L : Layout ρ θ) (M : Bodies P ρ θ)

theorem selected_mark (y i : V) (t : T) (hi : L.tag i = t ∧ L.path i = []) :
    selected lt r O M y t ≤ mark lt r O L M y i := by
  apply (mark_iff lt r O L M).mpr
  intro w h
  simp only [query,hi.1,hi.2,List.reverse_nil,List.nil_append]
  exact M.read _ t w h

theorem branch_live (x y : V) (b : Branch ρ θ) :
    branch lt r O M x y b ≤ r.down x y := by
  rcases b with a|⟨v,t⟩
  · exact inf_le_left.trans inf_le_right
  exact inf_le_left.trans (inf_le_left.trans inf_le_right)

theorem branch_inj (x y z : V) (b : Branch ρ θ) (ne : y ≠ z) :
    Disjoint (branch lt r O M x y b) (branch lt r O M x z b) := by
  rcases b with a|⟨v,t⟩
  · exact (O.single x (smallPort lt a) y z ne).mono inf_le_right inf_le_right
  exact (O.single x v y z ne).mono (inf_le_left.trans inf_le_right)
    (inf_le_left.trans inf_le_right)

theorem branch_single (x y : V) (b b' : Branch ρ θ) (ne : b ≠ b') :
    Disjoint (branch lt r O M x y b) (branch lt r O M x y b') := by
  rcases b with a|⟨v,t⟩ <;> rcases b' with a'|⟨w,s⟩
  · have diff := (smallPort_inj lt).ne (show a ≠ a' from fun e => ne (congrArg Sum.inl e))
    exact (O.once x y _ _ diff).mono inf_le_right inf_le_right
  · exact (disjoint_compl_right : Disjoint (low θ G x) (low θ G x)ᶜ).mono
      (inf_le_left.trans inf_le_left) (inf_le_left.trans (inf_le_left.trans inf_le_left))
  · exact (disjoint_compl_left : Disjoint (low θ G x)ᶜ (low θ G x)).mono
      (inf_le_left.trans (inf_le_left.trans inf_le_left)) (inf_le_left.trans inf_le_left)
  · rcases eq_or_ne v w with rfl|diff
    · have nt : t ≠ s := fun e => ne (by rw [e])
      exact (M.once (table lt r O y) t s nt).mono inf_le_right inf_le_right
    exact (O.once x y v w diff).mono (inf_le_left.trans inf_le_right)
      (inf_le_left.trans inf_le_right)

/-- An internal step follows the next row of the same table. A step at
an exit uses the newly selected table with an empty path. -/
theorem branch_mark (x i y : V) (b : Branch ρ θ) :
    mark lt r O L M x i ⊓ branch lt r O M x y b ≤ mark lt r O L M y (L.child i b) := by
  rcases b with a|⟨v,t⟩
  · let c := mark lt r O L M x i ⊓ branch lt r O M x y (.inl a)
    apply (mark_iff lt r O L M).mpr
    intro w h
    have eq := (mark_iff lt r O L M (c := c) (x := x) (i := i)).mp inf_le_left (a :: w) h
    have row : c ⊓ table lt r O x (a :: w) h = c ⊓ table lt r O y w h :=
      Plain.row_eval (R := inside lt r O x a)
        (fun u z => branch_inj lt r O M x u z (.inl a)) y
        (show c ≤ inside lt r O x a y from inf_le_right) (fun z => table lt r O z w h)
    have shift : query L M i (a :: w) h = query L M (L.child i (.inl a)) w h := by
      simp only [query,(L.extend i a).1,(L.extend i a).2,List.reverse_cons,
        List.append_assoc,List.singleton_append]
    exact row.symm.trans (eq.trans (congrArg (c ⊓ ·) shift))
  · exact inf_le_right.trans (inf_le_right.trans
      (selected_mark lt r O L M y _ t (L.renew i v t)))

#check selected_mark
#check branch_live
#check branch_mark
#check branch_inj
#check branch_single
#print axioms selected_mark
#print axioms branch_live
#print axioms branch_mark
#print axioms branch_inj
#print axioms branch_single
end MixedBV.Wood
end
