import IU11121RowsDyadicBound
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

def smallNum (V : ZFCModel.{0}) : Nat → Iℕ V
  | 0 => 0
  | n+1 => smallNum V n + 1

theorem num_val (V : ZFCModel.{0}) (n : Nat) :
    (smallNum V n).val = numeral V.toSets n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [smallNum,next_val,ih,numeral]

theorem grows (k a : Iℕ V) :
    ∃ y, V.mem y V.omega ∧ Growth V.toSets k.val a.val y ∧ y ≠ V.empty := by
  let c := internalExp 2 (k + k + smallNum V 7)
  let w := internalExp 2 c
  let s := internalExp 2 (k + smallNum V 3)
  let t := internalExp 2 s
  let u := (t+1)*a
  have h : 0 < w := exp_pos (two_positive V) c
  refine ⟨_,(u+w*w).num,?_,ProductSpace.N.pos.mp
    ((ProductSpace.N.nonneg u).trans_lt (plus_incr _ (times_pos h h)))⟩
  unfold Growth
  rw [← num_val V 7,← num_val V 3]
  refine ⟨(k+k).val,(k+k+smallNum V 7).val,c.val,w.val,(k+smallNum V 3).val,
    s.val,t.val,u.val,(w*w).val,(internalExp w (w*w)).val,
    (internalExp (w+1) (w*w)).val,(w*internalExp w (w*w)).val,
    plus_spec _ _,plus_spec _ _,binary_power.mpr rfl,binary_power.mpr rfl,
    plus_spec _ _,binary_power.mpr rfl,binary_power.mpr rfl,?_,plus_spec _ _,
    power_read.mpr rfl,?_,mul_iff.mpr rfl,ProductSpace.N.lt.mp (exp_growth h)⟩
  · rw [← next_val]
    exact mul_iff.mpr rfl
  rw [← next_val]
  exact power_read.mpr rfl

theorem dGrowth (V : ZFCModel.{0}) (k x y : Nat) :
    V.D (fun z => Growth V.toSets (z k) (z x) (z y)) := by
  unfold Growth
  repeat' first | apply codeNatAdd |
    apply codeNatMul | apply codepowerNat | apply liftpowerNat | apply liftNatAdd |
    apply liftNatMul | apply D.some | apply D.both | apply D.atom | apply tIndex | apply tTwo | apply tSucc

def RowScale (V : ZFCModel.{0}) (k f : V.obj) :=
  V.Map f V.omega V.omega ∧
  (∃ u, NatAdd V.toSets k (numeral V.toSets 4) u ∧ powerNat V.toSets V.two u (V.app f V.empty)) ∧
  ∀ i, V.mem i V.omega → Growth V.toSets k (V.app f i) (V.app f (V.succ i)) ∧
    V.app f (V.succ i) ≠ V.empty

theorem scale_row (mk : V.mem k V.omega) : ∃ f, RowScale V k f := by
  obtain ⟨r,hr⟩ := V.relate V.omega V.omega (push k (V.env V.empty))
    (fun s => Growth V.toSets (s 2) (s 0) (s 1) ∧ s 1 ≠ s 3)
    ((dGrowth V 5 0 1).both (D.neg (D.equal V 1 6)))
  obtain ⟨g,mg,rg⟩ := select hr (fun x m => grows (V:=V) ⟨k,mk⟩ ⟨x,m⟩)
  let a : Iℕ V := ⟨k,mk⟩
  let n := a + smallNum V 4
  obtain ⟨f,mf,run⟩ := V.iterate mg (internalExp 2 n).num
  refine ⟨f,mf,⟨n.val,?_,?_⟩,?_⟩
  · rw [← num_val]
    exact plus_spec a _
  · rw [map_at mf run.1]
    exact binary_power.mpr rfl
  intro i mi
  rw [V.run_eval mg mf run i mi]
  exact rg _ (mf.2 _ mi).1

end
end IU11121.Spectra.FreshRows
