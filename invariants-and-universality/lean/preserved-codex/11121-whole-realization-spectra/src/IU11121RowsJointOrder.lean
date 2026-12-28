import IU11121RowsMatrixMap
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

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

def JointOrder (V : ZFCModel.{0}) (d f h : V.obj) :=
  ∀ i, V.mem i V.omega →
    V.app h (V.ordered V.empty i) = V.app f i ∧
    V.app h (V.ordered V.one i) = V.ordered i (V.app d i)

theorem two_slots (sq : ProdSet V.toSets V.two V.omega K) (mk : V.mem k K) :
    ∃ i, V.mem i V.omega ∧ (k = V.ordered V.empty i ∨ k = V.ordered V.one i) := by
  obtain ⟨a,i,ma,mi,rfl⟩ := (sq _).mp mk
  rcases (two_iff V.laws _).mp ma with rfl|rfl
  · exact ⟨i,mi,.inl rfl⟩
  exact ⟨i,mi,.inr rfl⟩

theorem joint_order (std : StandardApp V) (db : BitDomain V d V.omega J)
    (jb : JointBits V d V.omega L) (sq : ProdSet V.toSets V.two V.omega K)
    (mf : V.Map f V.omega J) (inj : V.InjOn f V.omega) (onto : V.Onto f V.omega J) :
    ∃ h, V.Map h K L ∧ V.InjOn h K ∧ V.Onto h K L ∧ JointOrder V d f h := by
  obtain ⟨r,rd⟩ := V.relate K L (push V.empty (push V.one (push f (V.env d))))
    (fun z => ∃ i, (z 0 = V.ordered (z 2) i ∧ z 1 = V.app (z 4) i) ∨
      (z 0 = V.ordered (z 3) i ∧ z 1 = V.ordered i (V.app (z 5) i))) (by solveTree11121 std)
  have sub := joint_in db jb (fun _ m => m)
  obtain ⟨h,mh,ev⟩ := select rd (by
    intro k mk
    obtain ⟨i,mi,rfl|rfl⟩ := two_slots sq mk
    · exact ⟨_,sub _ (mf.2 _ mi).1,i,.inl ⟨rfl,rfl⟩⟩
    exact ⟨_,joint_out jb mi,i,.inr ⟨rfl,rfl⟩⟩)
  have left (i) (m : V.mem i V.omega) :=
    (prod_mem sq).mpr ⟨(two_iff V.laws _).mpr (.inl rfl),m⟩
  have right (i) (m : V.mem i V.omega) :=
    (prod_mem sq).mpr ⟨(two_iff V.laws _).mpr (.inr rfl),m⟩
  have read : JointOrder V d f h := by
    intro i mi
    constructor
    · obtain ⟨j,⟨e,k⟩|⟨e,_⟩⟩ := ev _ (left _ mi)
      · obtain ⟨_,rfl⟩ := ordered_inj (M:=V) e
        exact k
      exact ((one_ne V.laws) (ordered_inj (M:=V) e).1.symm).elim
    obtain ⟨j,⟨e,_⟩|⟨e,k⟩⟩ := ev _ (right _ mi)
    · exact ((one_ne V.laws) (ordered_inj (M:=V) e).1).elim
    obtain ⟨_,rfl⟩ := ordered_inj (M:=V) e
    exact k
  refine ⟨h,mh,?_,?_,read⟩
  · intro a b ma mb e
    obtain ⟨i,mi,rfl|rfl⟩ := two_slots sq ma <;>
      obtain ⟨j,mj,rfl|rfl⟩ := two_slots sq mb
    · rw [(read _ mi).1,(read _ mj).1] at e
      rw [inj _ _ mi mj e]
    · rw [(read _ mi).1,(read _ mj).2] at e
      exact (not_input db _ (e ▸ (mf.2 _ mi).1)).elim
    · rw [(read _ mi).2,(read _ mj).1] at e
      exact (not_input db _ (e.symm ▸ (mf.2 _ mj).1)).elim
    rw [(read _ mi).2,(read _ mj).2] at e
    rw [(ordered_inj (M:=V) e).1]
  intro z mz
  obtain ⟨i,j,mi,mj,rfl⟩ := (jb _).mp mz
  rcases (V.mem_succ _ _).mp mj with m|rfl
  · obtain ⟨t,mt,e⟩ := onto _ ((db _).mpr ⟨i,j,mi,m,rfl⟩)
    exact ⟨_,left _ mt,(read _ mt).1.trans e⟩
  exact ⟨_,right _ mi,(read _ mi).2⟩

end
end IU11121.Spectra.FreshRows
