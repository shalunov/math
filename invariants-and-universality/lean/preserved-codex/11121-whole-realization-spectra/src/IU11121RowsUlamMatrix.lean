import IU11121RowsInterClubs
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

open IU16410.CohenRealization

def ClosedUnbounded (V : ZFCModel.{0}) (k c e : V.obj) :=
  V.sub c k ∧ (∀ i, V.mem i k → ∃ j, V.mem j c ∧ V.mem i j) ∧
    ∀ i, V.mem i k → i ≠ e →
      (∀ j, V.mem j i → ∃ a, V.mem a c ∧ V.mem a i ∧ V.mem j a) → V.mem i c

def UlamPiece (V : ZFCModel.{0}) (w F a i d : V.obj) :=
  MinCof V w d ∧ V.mem a d ∧ ∃ f, V.atPair F d f ∧ V.atPair f a i

def StationaryPiece (V : ZFCModel.{0}) (k w e F a i : V.obj) :=
  ∀ C, ClosedUnbounded V k C e → ∃ d, V.mem d C ∧ UlamPiece V w F a i d

def UlamMatrix (V : ZFCModel.{0}) (F : V.obj) :=
  (∃ X, V.Map F V.omegaTwo X) ∧ ∀ d, V.mem d V.omegaTwo →
    V.Map (V.app F d) d V.omegaOne ∧ V.InjOn (V.app F d) d

theorem ulam_pieceD (V : ZFCModel.{0}) (w F a i d : ℕ) :
    V.D (fun z => UlamPiece V (z w) (z F) (z a) (z i) (z d)) := by
  unfold UlamPiece
  apply D.both (minCofD V w d)
  sets16410

theorem stationary_pieceD (V : ZFCModel.{0}) (k w e F a i : ℕ) :
    V.D (fun z => StationaryPiece V (z k) (z w) (z e) (z F) (z a) (z i)) := by
  unfold StationaryPiece
  apply D.every
  apply D.imp (clubD V (k+1) 0 (e+1))
  exact D.some ((D.atom V 0 1).both (ulam_pieceD V (w+2) (F+2) (a+2) (i+2) 0))

theorem ulam_matrix (V : ZFCModel.{0}) : ∃ F, UlamMatrix V F := by
  let rel : GroundRelation V := fun z d f => V.Map f d (z 0) ∧ V.InjOn f d
  have cr : InternallyCodedRelation V rel := by
    intro ι d f
    unfold rel
    sets16410
  have one : V.InfiniteCard V.omegaOne := ⟨V.laws.omegaOne_spec.1,.inr V.laws.omegaOne_spec.2.1⟩
  obtain ⟨X,F,mf,v⟩ := witness_function (A:=V.omegaTwo) cr (V.env V.omegaOne)
    fun _ m => below_next V.laws.omegaTwo_spec one m
  exact ⟨F,⟨_,mf⟩,v⟩

theorem stationary_color (mat : UlamMatrix V F) (ma : V.mem a V.omegaTwo) :
    ∃ i, V.mem i V.omegaOne ∧ StationaryPiece V V.omegaTwo V.omegaOne V.empty F a i := by
  by_contra no
  let rel : GroundRelation V := fun z i C => ClosedUnbounded V (z 0) C (z 2) ∧
    ¬ ∃ d, V.mem d C ∧ UlamPiece V (z 1) (z 3) (z 4) i d
  have code : InternallyCodedRelation V rel := by
    intro ι i C
    unfold rel
    apply D.both (clubD V (ι 0) C (ι 2))
    exact (D.some ((D.atom V 0 (C+1)).both
      (ulam_pieceD V (ι 1+1) (ι 3+1) (ι 4+1) (i+1) 0))).neg
  let ctx := push V.omegaTwo (push V.omegaOne (push V.empty (push F (V.env a))))
  obtain ⟨X,g,mg,z⟩ := witness_function (A:=V.omegaOne) code ctx (by
    intro i mi
    by_contra n
    apply no
    refine ⟨i,mi,?_⟩
    intro C cl
    by_contra bad
    exact n ⟨C,cl,bad⟩)
  obtain ⟨d,md,cof,ad,h⟩ := common_clubs mg (fun i mi => (z _ mi).1) ma
  obtain ⟨Y,mf⟩ := mat.1
  obtain ⟨mi,at'⟩ := (mat.2 d md).1.2 _ ad
  exact (z _ mi).2 ⟨d,h _ mi,first_cofinality.mpr cof,ad,_,(mf.2 _ md).2,at'⟩

end
end IU11121.Spectra.FreshRows
