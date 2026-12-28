import IU11121RowsIncrement
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N

theorem count_decomposition (hb : FiniteSet V b) (sub : V.sub a b)
    (diff : IU11121.Diff V.toSets b a t) : number V b = number V a + number V t := by
  have ht := fin_sub hb (show V.sub t b from fun _ m => ((diff _).mp m).1)
  apply sum_count (fin_sub hb sub) ht
  · exact fun _ ma mt => ((diff _).mp mt).2 ma
  intro x
  constructor
  · intro m
    by_cases h : V.mem x a
    · exact .inl h
    exact .inr ((diff _).mpr ⟨m,h⟩)
  exact fun h => h.elim (sub _) fun m => ((diff _).mp m).1

theorem internal_gap (h : α ≤ β) : ∃ n : Iℕ V, β = α+n := by
  obtain ⟨t,d⟩ := difference V.laws β.val α.val
  have eq := count_decomposition β.finite h d
  rw [number_val,number_val] at eq
  exact ⟨_,eq⟩

def BinarySum (V : ZFCModel.{0}) (a b : V.obj) :=
  ∃ s x y z, NatAdd V.toSets a b s ∧ powerNat V.toSets V.two a x ∧
    powerNat V.toSets V.two b y ∧ powerNat V.toSets V.two s z ∧ NatMul V.toSets x y z

theorem binarySum_read : BinarySum V α.val β.val ↔
    internalExp 2 (α+β) = internalExp 2 α * internalExp 2 β := by
  constructor
  · rintro ⟨s,x,y,z,sum,hx,hy,hz,m⟩
    rw [add_iff] at sum
    subst s
    rw [binary_power] at hx hy hz
    subst x y z
    exact ProductSpace.N.ext (mul_iff.mp m)
  intro eq
  exact ⟨_,_,_,_,plus_spec _ _,binary_power.mpr rfl,binary_power.mpr rfl,
    binary_power.mpr rfl,mul_iff.mpr (congrArg ProductSpace.N.val eq)⟩

theorem binary_sum (a b : Iℕ V) : internalExp 2 (a+b) = internalExp 2 a * internalExp 2 b := by
  have h := V.induct (V.env a.val) (fun z => BinarySum V (z 1) (z 0)) (by
    unfold BinarySum
    repeat' first | apply codeNatAdd | apply codeNatMul |
      apply liftpowerNat | apply tTwo | apply tIndex | apply D.some | apply D.both)
  apply binarySum_read.mp
  refine h ?_ ?_ _ b.num
  · apply (binarySum_read (α:=a) (β:=0)).mpr
    rw [add_zero,exp_zero,mul_one]
  intro n mn ih
  let k : Iℕ V := ⟨n,mn⟩
  have eq := (binarySum_read (α:=a) (β:=k)).mp ih
  change BinarySum V a.val (V.succ k.val)
  rw [← next_val,binarySum_read,← add_assoc,exp_next,eq,exp_next,mul_assoc]

theorem binary_mono (h : α ≤ β) : internalExp 2 α ≤ internalExp 2 β := by
  obtain ⟨n,rfl⟩ := internal_gap h
  rw [binary_sum]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (ge_one (exp_pos (two_positive V) n))
    (ProductSpace.N.nonneg (internalExp 2 α))

theorem binary_dominates (a : Iℕ V) : a < internalExp 2 a := by
  have h := exp_bernoulli 1 a
  have ind := V.induct (V.env (1 : Iℕ V).val)
    (fun z => powerNat V.toSets (z 1) (z 0) (z 1)) (codepowerNat V 1 0 1)
  have h1 : internalExp 1 a = 1 := by
    apply Eq.symm
    apply ProductSpace.N.ext
    apply power_read.mp
    refine ind ?_ ?_ _ a.num
    · exact (power_read (α:=1) (β:=0)).mpr (by rw [exp_zero];rfl)
    intro n mn ih
    let k : Iℕ V := ⟨n,mn⟩
    have eq : (1 : Iℕ V) = internalExp 1 k := ProductSpace.N.ext
      ((power_read (α:=1) (β:=k)).mp ih)
    change powerNat V.toSets (1 : Iℕ V).val (V.succ k.val) (1 : Iℕ V).val
    rw [← next_val,power_read,exp_next,mul_one,← eq]
  rw [h1,mul_one,one_mul,one_add_one_eq_two,add_comm] at h
  exact step_le.mp h

end
end IU11121.Spectra.FreshRows
