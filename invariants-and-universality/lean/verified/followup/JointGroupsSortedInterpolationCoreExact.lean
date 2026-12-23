module
public import JointGroupsSortedInterpolationBoundsExact
public import JointGroupsSortedInterpolationMaxExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def JointSubsetNumber {I : Type u} (J : ExceptionIdeal I) (X : I → Type u) (a b : I → Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | SetCover J X a b q}
def JointBinarySetNumber {I : Type u} (J : ExceptionIdeal I) (a b : I → Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | JointBinarySetCover J a b q}
def JointSortedSetNumber {I : Type u} (J : ExceptionIdeal I) (P : I → SortedOperationSignature.{u})
    (a b : I → Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | JointSortedSetCover J P a b q}
def JointSortedOrdinaryNumber {I : Type u} (J : ExceptionIdeal I) (P : I → SortedOperationSignature.{u})
    (a b : I → Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | JointSortedOrdinaryCover J P a b q}
def JointSortedPureNumber {I : Type u} (J : ExceptionIdeal I) (P : I → SortedOperationSignature.{u})
    (a b : I → Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | JointSortedPureCover J P a b q}

theorem joint_sorted_interpolation_core {I : Type u} (J : ExceptionIdeal I)
    (P : I → SortedOperationSignature.{u}) [∀ i, Countable (P i).sorts] [∀ i, Countable (P i).Sym]
    {a b : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (hab : ∀ i, a i ≤ b i)
    (hNonUnary : ∀ i, ∃ f : (P i).Sym, 2 ≤ (P i).arity f) :
    let m := JointSortedSetNumber J P a b
    let t := JointSortedOrdinaryNumber J P a b
    let ρ := JointSortedPureNumber J P a b
    let M := JointBinarySetNumber J a b
    let E := JointSubsetNumber J (fun _ => RealAlphabet.{u}) a b
    let L := JointSubsetNumber J (fun i => (b i ^ ℵ₀).ord.ToType) a b
    (max m E ≤ t ∧ t ≤ ρ ∧ ρ ≤ min M (max m L)) ∧
    ((∀ i, b i ^ ℵ₀ = max (b i) (2 ^ ℵ₀)) → t = max m E ∧ ρ = max m E) := by
  dsimp only
  obtain ⟨q,hB⟩ := joint_binary_set_cover_exists J hab
  have hP := joint_sorted_pure_of_binary J P ha hab q hB
  have hO := joint_sorted_ordinary_of_pure J P q hP
  have hS := joint_sorted_set_of_ordinary J P ha q hO
  have hlm : JointSortedSetNumber J P a b ≤ JointSortedOrdinaryNumber J P a b :=
    coverNumber_antitone ⟨q,hO⟩ (joint_sorted_set_of_ordinary J P ha)
  have hlE : JointSubsetNumber J (fun _ => RealAlphabet.{u}) a b ≤ JointSortedOrdinaryNumber J P a b :=
    coverNumber_antitone ⟨q,hO⟩ (joint_interpolation_real_lower J P ha (fun i => (ha i).trans (hab i)) hNonUnary)
  have hmid : JointSortedOrdinaryNumber J P a b ≤ JointSortedPureNumber J P a b :=
    coverNumber_antitone ⟨q,hP⟩ (joint_sorted_ordinary_of_pure J P)
  have huM : JointSortedPureNumber J P a b ≤ JointBinarySetNumber J a b :=
    coverNumber_antitone ⟨q,hB⟩ (joint_sorted_pure_of_binary J P ha hab)
  let m := JointSortedSetNumber J P a b
  let L := JointSubsetNumber J (fun i => (b i ^ ℵ₀).ord.ToType) a b
  have hm₀ : {k | JointSortedSetCover J P a b k}.Nonempty := ⟨q,hS⟩
  have hs : JointSortedSetCover J P a b m := csInf_mem hm₀
  have hL₀ : {k | SetCover J (fun i => (b i ^ ℵ₀).ord.ToType) a b k}.Nonempty :=
    joint_setCover_exists J _ hab
  have hL : SetCover J (fun i => (b i ^ ℵ₀).ord.ToType) a b L := csInf_mem hL₀
  have hu : JointSortedPureNumber J P a b ≤ max m L := csInf_le (OrderBot.bddBelow _)
    (joint_interpolation_max_upper J P ha hab hs hL)
  refine ⟨⟨max_le hlm hlE,hmid,le_min huM hu⟩,fun hA => ?_⟩
  have hEq : L = JointSubsetNumber J (fun _ => RealAlphabet.{u}) a b := by
    apply congrArg sInf
    ext k
    exact max_continuum_setCover J (fun i => (Cardinal.mk_ord_toType _).trans (hA i)) k
  rw [hEq] at hu
  exact ⟨le_antisymm (hmid.trans hu) (max_le hlm hlE),le_antisymm hu ((max_le hlm hlE).trans hmid)⟩

#print axioms joint_sorted_interpolation_core
end
end IU.Root.Ch17.JointGroups
