import IU11121RowsWordMinimum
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

theorem dense_word_sequence (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (stable : StableWords V κ Φ N E) (legal : LegalWords V N E) (p : V.obj) :
    ∃ F X, V.Map F V.omega X ∧ ∀ i, V.mem i V.omega →
      DenseUnder V κ Φ N p (V.app F i) ∧ DecidesWords V κ Φ N E i (V.app F i) := by
  obtain ⟨P⟩ := tree_code std κ Φ N
  obtain ⟨R,rr⟩ := V.relate V.omega (V.power P.carrier)
    (push Φ (push N (push E (V.env P.carrier))))
    (fun z => ∀ w, V.mem w (z 1) ↔ V.mem w (z 5) ∧ Resolves V κ (z 2) (z 3) (z 4) (z 0) w)
    (by repeat' first | apply dResolves std | apply D.iff | apply D.every | apply D.atom | apply D.both)
  obtain ⟨F,mf,ev⟩ := select rr (by
    intro i _
    obtain ⟨S,cut⟩ := V.cut P.carrier (push Φ (push N (push E (V.env i))))
      (fun z => Resolves V κ (z 1) (z 2) (z 3) (z 4) (z 0)) (by apply dResolves std)
    exact ⟨S,(V.laws.power_spec _ _).mpr (fun _ m => ((cut _).mp m).1),cut⟩)
  refine ⟨F,_,mf,?_⟩
  intro i mi
  constructor
  · intro q cq _
    obtain ⟨w,cw,wq,rw⟩ := resolve_words std sc stable legal mi cq
    exact ⟨w,(ev _ mi _).mpr ⟨(P.valid _).mpr cw,rw⟩,cw,wq⟩
  exact fun w u v mw _ => ((ev _ mi _).mp mw).2 u v

theorem measured_hit (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (cp : InternalTree.Condition V.toSets κ Φ N p) (ok : side = true → κ = .star)
    (me : V.mem e V.omega) (df : DigitWord V N e f) (amp : AmpleAt V κ Φ N p E e f)
    (legal : LegalWords V N E) (closed : PrefixClosed V E) (stable : StableWords V κ Φ N E)
    (bk : DigitBook V N d C) (db : BitDomain V d V.omega J)
    (jb : JointBits V d V.omega L) (P : Data V L Z b c g μ) :
    ∃ A, IU11121.Positive V.toSets b μ A ∧ ∀ w, V.mem w A → PathOutcome V κ side Φ N p E d C J w := by
  obtain ⟨F,X,mf,dense⟩ := dense_word_sequence std sc stable legal p
  let l : Iℕ V := ⟨e,me⟩
  obtain ⟨q,T,r,k,qp,cq,tree,nn,nd,lk,mass,norm,rd⟩ :=
    high_reading std sc cp mf (fun _ m => (dense _ m).1) (l+16) 1 ProductSpace.N.one_pos
  let j : Iℕ V := ⟨k,nd.1⟩
  have high : l + 16 ≤ j := lk
  have big : 16 ≤ internalExp 2 j :=
    ((le_add_of_nonneg_left (ProductSpace.N.nonneg l)).trans high).trans (binary_dominates j).le
  have ek := ProductSpace.N.sub.mp ((le_add_of_nonneg_right (ProductSpace.N.nonneg 16)).trans high)
  have amp' : AmpleAt V κ Φ N q E e f :=
    fun _ _ na ea box _ cu uq => amp _ _ na ea box _ cu (InternalTree.trans _ uq qp)
  have reads : ReadsWords V κ Φ N q T E :=
    fun _ m => ⟨_,rd _ m,(dense _ m).2⟩
  rw [one_add_one_eq_two] at mass
  obtain ⟨A,pos,all⟩ := positive_trials std sc cq ok tree nn (k:=j) nd big norm mass me df ek
    amp' closed stable reads bk db jb P
  refine ⟨A,pos,?_⟩
  intro w mw
  obtain ⟨x,y,dx,my,code,u,U,s,cu,uq,tu,accept,fit⟩ := all _ mw
  exact ⟨x,y,dx,my,code,u,U,s,cu,InternalTree.trans _ uq qp,tu,accept,fit⟩

end
end IU11121.Spectra.FreshRows
