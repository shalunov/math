import IU11121RowsFreeDigitCount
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
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

theorem reciprocal_bound {A' B' L' : Iℕ V}
    (pos : 0 < B') (floor : B' ≤ L' * A') (w : Weight A' B' x)
    (r : Weight 1 L' y) (lp : 0 < L') : V.sub y x := by
  intro z mz
  obtain ⟨pr,lt⟩ := (r _).mp mz
  refine (w _).mpr ⟨pr,?_⟩
  obtain ⟨a,b,_,bp,rfl⟩ := read_pos pr
  have le := (frac_lt (A:=a) (C:=1) bp lp).mp lt
  rw [one_mul] at le
  have ap : 0 < A' := lt_of_not_ge (fun h => pos.not_ge (floor.trans
    ((mul_le_mul_of_nonneg_left h lp.le).trans_eq (mul_zero _))))
  apply (frac_lt (A:=a) (C:=A') bp pos).mpr
  calc
    _ ≤ a * (L' * A') := mul_le_mul_of_nonneg_left floor (ProductSpace.N.nonneg _)
    _ = A' * (a * L') := by ring
    _ < _ := mul_lt_mul_of_pos_left le ap

def trialFactor (k : Iℕ V) := 8 * internalExp 2 k

theorem factor_pos (k : Iℕ V) : 0 < trialFactor k := by
  have pos : 0 < (8:Iℕ V) := (two_positive V).trans_le
    ((le_add_of_nonneg_right (ProductSpace.N.nonneg (6:Iℕ V))).trans_eq (by ring))
  exact times_pos pos (exp_pos (two_positive V) _)

theorem trial_measure (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (cp : InternalTree.Condition V.toSets κ Φ N p) (ok : side = true → κ = .star)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    {k a : Iℕ V} (nd : Node V.toSets κ N r k.val)
    (large : 16 ≤ internalExp 2 k) (norm : MinNorm V p T (1:Iℕ V).val)
    (mass : Sustains V κ N p T r (1:Iℕ V).val (2:Iℕ V).val)
    (df : DigitWord V N e f) (ek : V.sub e k.val) (ka : k ≤ a)
    (amp : ∀ X, DigitBox V N a.val e f X → AmpleWords V κ Φ N p E X)
    (bk : DigitBook V N d C) (de : BitDomain V d e B) (me : V.mem e V.omega)
    (small : Space V B H) (ja : JointBits V d a.val K) (da : BitDomain V d a.val I)
    (jb : JointBits V d V.omega L) (P : Data V L Z b c g μ)
    (ev : TrialEvent V κ side Φ N p T r E d C a.val I K Z S V.one (16:Iℕ V).val)
    (floor : Weight 1 (number V H * trialFactor k) z) :
    V.mem S b ∧ V.sub z (V.app μ S) := by
  obtain ⟨X,box,fs⟩ := digit_box std sc (a:=a) e f
  obtain ⟨Y,sp⟩ := V.map_space a.val V.two
  obtain ⟨J,pr⟩ := V.cartesian X Y
  obtain ⟨G,sub,sz,pass⟩ :=
    trial_count std sc cp ok tree nd large norm mass box ek ka sp pr fs (amp X box)
  obtain ⟨A,tab⟩ := tabulate V K S
  have cnt := table_captures std bk a.num da ja jb P.alg.1 box sp pr fs sub pass ev tab
  have ea := join_sub (V:=V) ek (ProductSpace.N.sub.mp ka)
  obtain ⟨U,diff⟩ := difference V.laws K B
  obtain ⟨Q,extra⟩ := V.map_space U V.two
  have free := free_digit_count std sc bk a.num da ja de ea df box sp pr fs diff extra
  obtain ⟨F,big⟩ := V.map_space K V.two
  have fin : FiniteSubset V.toSets K L :=
    ⟨joint_mono ja jb (V.omega_ord.1 _ a.num),finite_joint bk.1 a.num ja⟩
  have bound : number V F ≤ number V H * trialFactor k * number V A := by
    rw [relative_space_count P.alg.1 (joint_in de ja ea) fin small big diff extra,mul_assoc]
    exact mul_le_mul_of_nonneg_left (free.trans (sz.trans (mul_le_mul_of_nonneg_left cnt
      (factor_pos k).le))) (ProductSpace.N.nonneg _)
  have sz' : V.sub S Z := fun _ m => ((ev _).mp m).1
  have ctl := trial_controls ev
  have ms := (P.led.1 _).mpr ⟨sz',K,fin,ctl⟩
  refine ⟨P.field ms,?_⟩
  rw [P.same ms]
  exact reciprocal_bound (space_pos fin.2 big) bound
    (value P.alg.1 P.led sz' fin ctl tab big) floor
    (times_pos (space_pos (finite_bits bk me de) small) (factor_pos k))

end
end IU11121.Spectra.FreshRows
