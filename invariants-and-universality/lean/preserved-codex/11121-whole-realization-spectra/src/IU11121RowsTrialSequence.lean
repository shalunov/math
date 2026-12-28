import IU11121RowsTailBound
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

theorem dBitDomain (std : StandardApp V) (d a J : Nat) :
    V.D (fun z => BitDomain V (z d) (z a) (z J)) := by
  unfold BitDomain
  solveTree11121 std

def TrialSequence (V : ZFCModel.{0}) (κ : Measured.Kind) (side : Bool)
    (Φ N p T r E d C Z b F : V.obj) :=
  V.Map F V.omega b ∧ ∀ a, V.mem a V.omega → ∃ I K, BitDomain V d a I ∧ JointBits V d a K ∧
    TrialEvent V κ side Φ N p T r E d C a I K Z (V.app F a) V.one (16:Iℕ V).val

theorem trial_sequence (std : StandardApp V) (κ : Measured.Kind) (side : Bool)
    (bk : DigitBook V N d C) (jb : JointBits V d V.omega L) (P : Data V L Z b c g μ)
    (Φ p T r E : V.obj) : ∃ F, TrialSequence V κ side Φ N p T r E d C Z b F := by
  obtain ⟨R,rr⟩ := V.relate V.omega b (push Φ (push N (push p (push T (push r (push E
    (push d (push C (push Z (push V.one (V.env (16:Iℕ V).val)))))))))))
    (fun z => ∃ I K, BitDomain V (z 8) (z 0) I ∧ JointBits V (z 8) (z 0) K ∧
      TrialEvent V κ side (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 0)
        I K (z 10) (z 1) (z 11) (z 12))
    (by repeat' first | apply dTrialEvent std | apply dBitDomain std | apply dJointBits std | apply D.some | apply D.both)
  obtain ⟨F,mf,ev⟩ := select rr (by
    intro a ma
    have sub := V.omega_ord.1 _ ma
    obtain ⟨I,da⟩ := bit_domain std bk.1 sub
    obtain ⟨K,ja⟩ := joint_bits std bk.1 sub
    obtain ⟨S,h⟩ := trial_event std κ side Φ N p T r E d C a I K Z
    have fin : FiniteSubset V.toSets K L := ⟨joint_mono ja jb sub,finite_joint bk.1 ma ja⟩
    have sz : V.sub S Z := fun _ m => ((h _).mp m).1
    exact ⟨S,P.field ((P.led.1 _).mpr ⟨sz,K,fin,trial_controls h⟩),I,K,da,ja,h⟩)
  exact ⟨F,mf,ev⟩

theorem trial_frequent (bk : DigitBook V N d C)
    (db : BitDomain V d V.omega J) (jb : JointBits V d V.omega L)
    (dx : DigitWord V N V.omega x) (my : V.Map y V.omega V.two)
    (mw : V.Map w L V.two) (code : JointCode V d C V.omega J x y w)
    (tr : TrialSequence V κ side Φ N p T r E d C Z b F)
    (often : ∀ i, V.mem i V.omega → ∃ a, V.mem a V.omega ∧ V.sub i a ∧ V.mem w (V.app F a)) :
    FrequentPass V κ side Φ N p T r E x y := by
  intro i mi
  obtain ⟨a,ma,ia,hit⟩ := often i mi
  obtain ⟨I,K,da,ja,ev⟩ := tr.2 _ ma
  obtain ⟨_,u,v,h,du,mv,mh,hw,ch,good⟩ := (ev _).mp hit
  obtain ⟨ux,vy⟩ := (joint_code_sub bk (V.omega_ord.1 _ ma) (fun _ m => m)
    da db ja jb du dx mv my mh mw ch code).mpr hw
  exact ⟨a,u,v,ma,ia,du.1,mv,ux,vy,good⟩

end
end IU11121.Spectra.FreshRows
