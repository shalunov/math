import IU11121RowsBernoulli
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

theorem model_two (V : ZFCModel.{0}) : (2 : Iℕ V).val = V.two := by
  rw [← one_add_one_eq_two,next_val]
  rfl

theorem binary_power : powerNat V.toSets V.two β.val x ↔ x = (internalExp 2 β).val := by
  rw [← model_two,power_read]

theorem two_positive (V : ZFCModel.{0}) : (0 : Iℕ V) < 2 := by
  rw [← one_add_one_eq_two]
  exact next_pos _

theorem exp_binary_rise (n : Iℕ V) : internalExp 2 n < internalExp 2 (n+1) := by
  rw [exp_next,← one_add_one_eq_two,mul_add,mul_one]
  exact plus_incr _ (exp_pos (next_pos _) _)

def BinaryBounds (V : ZFCModel.{0}) (x y : V.obj) :=
  ∃ e n, powerNat V.toSets V.two e n ∧ V.sub n x ∧ V.mem x y ∧
    powerNat V.toSets V.two (V.succ e) y

theorem bounds_read : BinaryBounds V α.val β.val ↔
    ∃ k : Iℕ V, internalExp 2 k ≤ α ∧ α < β ∧ internalExp 2 (k+1) = β := by
  constructor
  · rintro ⟨e,n,hn,s,m,w⟩
    let k : Iℕ V := ⟨e,hn.2.1⟩
    have ev := (binary_power (β:=k)).mp hn
    have eq : β.val = (internalExp 2 (k+1)).val := (binary_power (β:=k+1)).mp (by
      rw [next_val];exact w)
    exact ⟨k,ProductSpace.N.sub.mpr (ev ▸ s),ProductSpace.N.lt.mpr m,ProductSpace.N.ext eq.symm⟩
  rintro ⟨k,le,lt,rfl⟩
  exact ⟨k.val,_,binary_power.mpr rfl,le,ProductSpace.N.lt.mp lt,by
    rw [← next_val];exact binary_power.mpr rfl⟩

theorem bounds_code (V : ZFCModel.{0}) (a b : Nat) :
    V.D (fun s => BinaryBounds V (s a) (s b)) := by
  unfold BinaryBounds
  apply D.some
  apply D.some
  exact (liftpowerNat (tTwo V) (tIndex V 1) (tIndex V 0)).both
    ((D.sub V 0 (a+2)).both ((D.atom V (a+2) (b+2)).both
      (liftpowerNat (tTwo V) (tSucc (tIndex V 1)) (tIndex V (b+2)))))

theorem power_bracket (h : 0 < α) :
    ∃ y, V.mem y V.omega ∧ BinaryBounds V α.val y := by
  have all := V.induct (push V.omega (V.env V.empty))
    (fun s => s 0 = s 2 ∨ ∃ y, V.mem y (s 1) ∧ BinaryBounds V (s 0) y)
    ((D.equal V 0 2).either (D.some ((D.atom V 0 2).both (bounds_code V 1 0))))
  suffices α.val = V.empty ∨ ∃ y, V.mem y V.omega ∧ BinaryBounds V α.val y from
    this.resolve_left (ProductSpace.N.pos.mp h)
  refine all (.inl rfl) ?_ _ α.num
  intro n mn ih
  let k : Iℕ V := ⟨n,mn⟩
  right
  change ∃ y, V.mem y V.omega ∧ BinaryBounds V (V.succ k.val) y
  rw [← next_val]
  suffices ∃ m : Iℕ V, internalExp 2 m ≤ k+1 ∧ k+1 < internalExp 2 (m+1) by
    obtain ⟨m,le,lt⟩ := this
    exact ⟨_,(internalExp 2 (m+1)).num,bounds_read.mpr ⟨_,le,lt,rfl⟩⟩
  rcases ih with zero|⟨y,my,e⟩
  · have eq : k = 0 := ProductSpace.N.ext zero
    refine ⟨0,?_,?_⟩
    · rw [eq,zero_add,exp_zero]
    simpa only [eq,zero_add,exp_zero] using exp_binary_rise (0 : Iℕ V)
  obtain ⟨m,le,lt,eq⟩ := (bounds_read (α:=k) (β:=⟨y,my⟩)).mp e
  have step := step_le.mpr lt
  rw [← eq] at step
  rcases step.lt_or_eq with l|e'
  · exact ⟨m,le.trans (le_add_of_nonneg_right (ProductSpace.N.nonneg _)),l⟩
  exact ⟨m+1,e'.ge,e'.trans_lt (exp_binary_rise _)⟩

end
end IU11121.Spectra.FreshRows
