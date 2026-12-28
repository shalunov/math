import IU1712DecisionSyntax
/-! Comparing the eight denials with the precise valency rules of the original Boolean lift. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2800000
noncomputable section
universe u
namespace IU1712.Stock
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code IU1712.Join
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  {J I : Type u} {K L X Y : ZFSet.{u}} {r v : Cardinal.{u}} {l : Levels r} {m : Arrow}
local notation "Alg" => PosetRO P
local notation "Vtx" => DeltaCount.Stage r
local notation "Matrix" => BooleanSimpleGraph Alg Vtx
local notation "Base" => ord r.ord
local notation "lab" => atOrd r.ord
local notation "Ext" => extension S.forcing G
local notation "Raw" => Relative.Code S.forcing
local notation "pc" => S.code.carrier
local notation "pt" => S.code.tag
variable (b : GroundZF S.M) (ac : OrdinalChoice S.M) (g : Generic S.forcing G)

variable {A H : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)}
  {f : DeltaCount.Stage r → DeltaCount.Stage r → PosetRO P}
  {z : DeltaCount.Stage r → DeltaCount.Stage r → DeltaCount.Stage r → DeltaCount.Stage r → PosetRO P}

def Violates (R : Alg → Alg → Prop) (p : P) : Prop :=
  ∃ a c, R a c ∧ condition p ≤ a ⊓ cᶜ

theorem decisionEq (R : Alg → Alg → Prop) :
    decisions R = {p | (∀ q ≤ p, ¬ Violates R q) ∨ Violates R p} := by
  ext p
  apply or_congr _ Iff.rfl
  constructor
  · rintro ok q hq ⟨a,c,r,k⟩
    have l : condition q ≤ c := (le_inf (condition_mono hq) (k.trans inf_le_left)).trans (ok _ _ r)
    exact IU1637.condition_nonzero _ (bot_unique ((le_inf l (k.trans inf_le_right)).trans
      inf_compl_eq_bot.le))
  · intro e a c k
    apply disjoint_compl_right_iff.mp
    rw [disjoint_iff,inf_assoc,← disjoint_iff,← le_compl_iff_disjoint_right]
    exact avoid.mpr (fun q hq t => e q hq ⟨a,c,k,t⟩)

theorem deny (l : Levels r) (p : P) :
    Violates (Rule l .valency A H f z) p ↔
      (∃ x, condition p ≤ (⨆ i, f x i)ᶜ) ∨
      (∃ x i j, i ≠ j ∧ condition p ≤ f x i ∧ condition p ≤ f x j) ∨
      (∃ x y i, x ≠ y ∧ condition p ≤ f x i ∧ condition p ≤ f y i) ∨
      (∃ x y i j, condition p ≤ f x i ∧ condition p ≤ f y j ∧
        condition p ≤ A.bit x y ∧ condition p ≤ (H.bit i j)ᶜ) ∨
      (∃ x y i j, condition p ≤ f x i ∧ condition p ≤ f y j ∧
        condition p ≤ H.bit i j ∧ condition p ≤ (A.bit x y)ᶜ) ∨
      (∃ x i y, condition p ≤ f x i ∧ condition p ≤ H.bit i y ∧
        condition p ≤ (⨆ t, z x i y t ⊓ A.bit x t)ᶜ) ∨
      (∃ x i y w t, y ≠ w ∧ condition p ≤ f x i ∧ condition p ≤ z x i y t ∧
        condition p ≤ z x i w t) ∨
      (∃ x i y w t, w ≠ t ∧ condition p ≤ f x i ∧ condition p ≤ z x i y w ∧
        condition p ≤ z x i y t) := by
  constructor
  · rintro ⟨a,c,h,e⟩
    cases h with
    | total x => exact .inl ⟨x,e.trans inf_le_right⟩
    | unique x i j ne =>
      exact .inr (.inl ⟨x,i,j,ne,le_inf_iff.mp (e.trans inf_le_left)⟩)
    | inj x y i ne =>
      exact .inr (.inr (.inl ⟨x,y,i,ne,le_inf_iff.mp (e.trans inf_le_left)⟩))
    | forth x y i j =>
      simp only [le_inf_iff,and_assoc] at e
      exact .inr (.inr (.inr (.inl ⟨x,y,i,j,e⟩)))
    | reflect x y i j =>
      simp only [le_inf_iff,and_assoc] at e
      exact .inr (.inr (.inr (.inr (.inl ⟨x,y,i,j,e⟩))))
    | cover _ x i y =>
      simp only [le_inf_iff,and_assoc] at e
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨x,i,y,e⟩)))))
    | mono _ x i y w t ne =>
      simp only [compl_bot,inf_top_eq,le_inf_iff,and_assoc] at e
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨x,i,y,w,t,ne,e⟩))))))
    | single _ x i y w t ne =>
      simp only [compl_bot,inf_top_eq,le_inf_iff,and_assoc] at e
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨x,i,y,w,t,ne,e⟩))))))
    | forward iso | backward iso => exact False.elim iso
  · rintro (⟨x,e⟩|⟨x,i,j,ne,e⟩|⟨x,y,i,ne,e⟩|⟨x,y,i,j,e⟩|⟨x,y,i,j,e⟩|
      ⟨x,i,y,e⟩|⟨x,i,y,w,t,ne,e⟩|⟨x,i,y,w,t,ne,e⟩)
    · exact ⟨_,_,.total x,le_inf le_top e⟩
    · exact ⟨_,_,.unique x i j ne,by simpa only [compl_bot,inf_top_eq,le_inf_iff] using e⟩
    · exact ⟨_,_,.inj x y i ne,by simpa only [compl_bot,inf_top_eq,le_inf_iff] using e⟩
    · exact ⟨_,_,.forth x y i j,by simpa only [le_inf_iff,and_assoc] using e⟩
    · exact ⟨_,_,.reflect x y i j,by simpa only [le_inf_iff,and_assoc] using e⟩
    · exact ⟨_,_,.cover (l := l) (m := .valency) True.intro x i y,by simpa only [le_inf_iff,and_assoc] using e⟩
    · exact ⟨_,_,.mono (l := l) (m := .valency) True.intro x i y w t ne,by
        simpa only [compl_bot,inf_top_eq,le_inf_iff,and_assoc] using e⟩
    · exact ⟨_,_,.single (l := l) (m := .valency) True.intro x i y w t ne,by
        simpa only [compl_bot,inf_top_eq,le_inf_iff,and_assoc] using e⟩

end IU1712.Stock
end
