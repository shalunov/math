import IU11121RowsTrialSequence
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

def AmpleAt (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p E e f : V.obj) :=
  ∀ a X, V.mem a V.omega → V.sub e a → DigitBox V N a e f X → AmpleWords V κ Φ N p E X

def PathOutcome (V : ZFCModel.{0}) (κ : Measured.Kind) (side : Bool)
    (Φ N p E d C J w : V.obj) :=
  ∃ x y, DigitWord V N V.omega x ∧ V.Map y V.omega V.two ∧ JointCode V d C V.omega J x y w ∧
    ∃ q U r, InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q p ∧
      InternalTree.Tree V.toSets κ Φ N q U r ∧ AcceptsPath V κ Φ N q E x ∧
        ∀ s, V.mem s U → FitsOutput V side s x y

theorem positive_trials (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (cp : InternalTree.Condition V.toSets κ Φ N p) (ok : side = true → κ = .star)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) (nn : Norms V.toSets T p)
    {k : Iℕ V} (nd : Node V.toSets κ N r k.val)
    (large : 16 ≤ internalExp 2 k) (norm : MinNorm V p T (1:Iℕ V).val)
    (mass : Sustains V κ N p T r (1:Iℕ V).val (2:Iℕ V).val)
    (me : V.mem e V.omega) (df : DigitWord V N e f) (ek : V.sub e k.val)
    (amp : AmpleAt V κ Φ N p E e f)
    (closed : PrefixClosed V E) (stable : StableWords V κ Φ N E) (reads : ReadsWords V κ Φ N p T E)
    (bk : DigitBook V N d C) (db : BitDomain V d V.omega J)
    (jb : JointBits V d V.omega L) (P : Data V L Z b c g μ) :
    ∃ A, IU11121.Positive V.toSets b μ A ∧ ∀ w, V.mem w A → PathOutcome V κ side Φ N p E d C J w := by
  obtain ⟨B,de⟩ := bit_domain std bk.1 (V.omega_ord.1 _ me)
  obtain ⟨H,small⟩ := V.map_space B V.two
  have hp := times_pos (space_pos (finite_bits bk me de) small) (factor_pos k)
  obtain ⟨z,wz⟩ := low_set 1 (number V H * trialFactor k)
  obtain ⟨F,tr⟩ := trial_sequence std κ side bk jb P Φ p T r E
  obtain ⟨A,ma,lower,often⟩ := limsup_lower std P tr.1 (weight_cut hp wz) (by
    intro i mi
    let j : Iℕ V := ⟨i,mi⟩
    let a := j+k
    have ka : k ≤ a := le_add_of_nonneg_left (ProductSpace.N.nonneg _)
    have ia : j ≤ a := le_add_of_nonneg_right (ProductSpace.N.nonneg _)
    obtain ⟨I,K,da,ja,ev⟩ := tr.2 _ a.num
    have ea := join_sub (V:=V) ek (ProductSpace.N.sub.mp ka)
    exact ⟨_,a.num,ProductSpace.N.sub.mp ia,(trial_measure std sc cp ok tree nd large norm mass
      df ek ka (fun _ h => amp _ _ a.num ea h) bk de me small ja da jb P ev wz).2⟩)
  refine ⟨A,⟨ma,?_⟩,?_⟩
  · intro eq
    obtain ⟨z',m⟩ := inhabited_of_ne (weight_pos ProductSpace.N.one_pos hp wz)
    exact V.laws.empty_spec _ (eq ▸ lower _ m)
  intro w mw
  obtain ⟨mz,fr⟩ := (often _).mp mw
  have mapw := (P.alg.1 _).mp mz
  obtain ⟨x,y,dx,my,code⟩ := decode_joint std sc bk (fun _ m => m) db jb mapw
  have freq := trial_frequent bk db jb dx my mapw code tr fr
  obtain ⟨q,U,cq,qp,tq,accept,fit⟩ :=
    frequent_acceptance std sc tree nn closed stable reads dx.1 my freq
  exact ⟨x,y,dx,my,code,q,U,r,cq,qp,tq,accept,fit⟩

end
end IU11121.Spectra.FreshRows
