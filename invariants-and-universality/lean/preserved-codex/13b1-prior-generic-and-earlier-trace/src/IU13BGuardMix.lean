import IU13BDigitActual

namespace IU13B1.Guard
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU13B1.Sparse IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective.Candidate
open IU11121.Forcing.Syntax
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 4000000
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ l g o z₀ : M.obj}
open IU13B1.Motion IU13B1.Supports IU13B1.TraceName
variable {L : Presentation P} {a₀ e₀ p₀ z₁ u₀ v₀ x₀ b₀ : M.obj} {yes : Bool} {θ : Formula}
open IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree
variable {b' t' : N.obj}
variable {Q c₀ S₀ L₀ D₀ Q₀ H₀ F₀ P₀ K₀ A₀ : M.obj} {φ ψ : Formula}
variable {l₀ : List Formula} {params : List M.obj}
open InternalTree.SyntaxAll IU13B1.Tail
variable {J P₁ L₁ T₁ D₁ : M.obj}
open IU13B1.Digit IU13B2.Dyadic.InternalTree.Construction
variable {u₁ u₂ u₃ u₄ u₅ u₆ w₁ w₂ w₃ π₁ v₁ v₂ v₃ a₁ d₁ d₂ e₁ e₂ j₁ j₂ b₁ b₂ : M.obj}

def Band (M : ZFCModel.{0}) (o R n x : M.obj) :=
  (∀ i, M.mem i x → M.mem i o ∧ M.atPair R n i) ∧
  ∀ i, M.mem i o → M.atPair R n i → M.mem i x

def Mix (M : ZFCModel.{0}) (o w x y : M.obj) :=
  ∃ z a R, z = M.empty ∧ a = M.succ z ∧ Chart M w R ∧ Band M o R z x ∧ Band M o R a y

theorem upBand (M : ZFCModel.{0}) (o R n x : Nat) :
    Up M (fun s => Band M (s o) (s R) (s n) (s x)) := by
  unfold Band
  apply Up.both
  · apply Up.all
    · exact Up.guard (atom M 0 (x+1)) ((atom M 0 (o+1)).up.both (edge M (R+1) (n+1) 0).up)
    exact fun _ tr _ m _ k => tr _ (m x) _ (not_imp.mp k).1
  apply Up.all
  · exact Up.guard (atom M 0 (o+1)) (Up.guard (edge M (R+1) (n+1) 0) (atom M 0 (x+1)).up)
  exact fun _ tr _ m _ k => tr _ (m o) _ (not_imp.mp k).1

theorem upMix (M : ZFCModel.{0}) (o w x y : Nat) :
    Up M (fun s => Mix M (s o) (s w) (s x) (s y)) := by
  unfold Mix
  apply Up.some
  apply Up.some
  apply Up.some
  exact (isZero M 2).both ((isNext M 1 2).both ((upChart M (w+3) 0).both
    ((upBand M (o+3) 0 2 (x+3)).both (upBand M (o+3) 0 1 (y+3)))))

theorem band_eq (h : Chart M w R) (l : Chart M w S) (n₀ : M.mem n M.omega)
    (a : Band M M.omega R n x) (b : Band M M.omega S n y) : x = y := by
  apply M.laws.ext
  intro i
  constructor
  · intro hi
    obtain ⟨t,m⟩ := a.1 i hi
    exact b.2 i t ((coincide h l n₀ t).mp m)
  intro hi
  obtain ⟨t,m⟩ := b.1 i hi
  exact a.2 i t ((coincide h l n₀ t).mpr m)

theorem Mix.unique (a : Mix M M.omega w x y) (b : Mix M M.omega w u v) : x = u ∧ y = v := by
  obtain ⟨_,_,R,rfl,rfl,h,l,k⟩ := a
  obtain ⟨_,_,S,rfl,rfl,m,t,e⟩ := b
  have z := M.laws.infinity.1.1
  exact ⟨band_eq h m z l t,band_eq h m (M.laws.infinity.1.2 _ z) k e⟩

end IU13B1.Guard
