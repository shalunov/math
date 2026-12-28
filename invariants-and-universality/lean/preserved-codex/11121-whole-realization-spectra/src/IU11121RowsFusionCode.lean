import IU11121RowsRenewal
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

def FusionFormula (V : ZFCModel.{0}) (κ : Measured.Kind)
    (Φ N P r F a b c i p : V.obj) :=
  ∃ D T d x y z u m k l, V.atPair F i D ∧
    powerNat V.toSets V.two i d ∧ NatMul V.toSets a d x ∧ NatMul V.toSets b d y ∧
    NatAdd V.toSets i c z ∧ u = V.succ d ∧ m = V.succ i ∧ k = V.succ y ∧ V.mem l V.omega ∧
    InternalTree.Tree V.toSets κ Φ N p T r ∧ Norms V.toSets T p ∧
    InternalTree.Refines V.toSets p P ∧ Sustains V κ N p T r u x ∧
    DecidingFront V κ Φ N P D y k z m p T l

theorem dFusionFormula (std : StandardApp V) (κ : Measured.Kind)
    (Φ N P r F a b c i p : Nat) :
    V.D (fun z => FusionFormula V κ (z Φ) (z N) (z P) (z r) (z F) (z a) (z b) (z c)
      (z i) (z p)) := by
  unfold FusionFormula
  repeat' first | apply dDecidingFront std | apply dSustains std | apply codeTree std | apply codeNorms std | apply codeRefines std | apply codeNatMul | apply codeNatAdd | apply liftpowerNat | apply D.atPair | apply D.some | apply D.both | apply lifteq | apply liftatom | apply tSucc | apply tOmega | apply tEmpty | apply tIndex

theorem dGuarded (std : StandardApp V) (q p i : Nat) :
    V.D (fun z => Guarded V (z q) (z p) (z i)) := by
  unfold Guarded
  repeat' first | apply codeRefines std | apply codeCell std | apply D.atPair | apply D.sub | apply D.either | apply D.every | apply D.imp | apply D.both | apply lifteq | apply tApp std | apply tIndex

def FusionRule (V : ZFCModel.{0}) (κ : Measured.Kind) : GroundStep V :=
  fun e i f p => FusionFormula V κ (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) i p ∧
    ∀ j q, V.atPair f j q → Guarded V p q j

theorem fusion_rule_code (std : StandardApp V) (κ : Measured.Kind) :
    StepCode V (FusionRule V κ) := by
  intro ι i f p
  unfold FusionRule
  repeat' first | apply dFusionFormula std | apply dGuarded std | apply D.atPair | apply D.both | apply D.every | apply D.imp

def fusionContext (V : ZFCModel.{0}) (Φ N P r F : V.obj) :=
  push Φ (push N (push P (push r (push F (push (4:Iℕ V).val
    (push (32:Iℕ V).val (V.env (6:Iℕ V).val)))))))

theorem fusion_rule_read {n : Iℕ V} (mf : V.Map F V.omega X) :
    FusionRule V κ (fusionContext V Φ N P r F) n.val f p ↔
      (∃ T, FusionState V κ Φ N P (V.app F n.val) p T r n) ∧
      ∀ j q, V.atPair f j q → Guarded V p q j := by
  apply and_congr_left
  intro _
  change FusionFormula V κ Φ N P r F (4:Iℕ V).val (32:Iℕ V).val (6:Iℕ V).val n.val p ↔ _
  constructor
  · rintro ⟨D,T,d,x,y,z,u,m,k,l,e,pw,dx,dy,nz,rfl,rfl,rfl,ml,tr,nn,ref,ms,df⟩
    rw [binary_power] at pw
    subst d
    rw [mul_iff] at dx dy
    rw [add_iff] at nz
    subst x y z
    rw [← next_val] at ms
    rw [← next_val,← next_val] at df
    rw [map_at mf e]
    exact ⟨T,tr,nn,ref,ms,l,ml,df⟩
  rintro ⟨T,tr,nn,ref,ms,l,ml,df⟩
  refine ⟨_,T,_,_,_,_,_,_,_,l,(mf.2 _ n.num).2,binary_power.mpr rfl,mul_iff.mpr rfl,
    mul_iff.mpr rfl,add_iff.mpr rfl,rfl,rfl,rfl,ml,tr,nn,ref,?_,?_⟩
  · rw [← next_val];exact ms
  rw [← next_val,← next_val]
  exact df

end
end IU11121.Spectra.FreshRows
