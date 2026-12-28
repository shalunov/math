import IU11121RowsTrialPacking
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
variable {R : V.obj} {side : Bool}

def EarlierBit (V : ZFCModel.{0}) (K I A j y : V.obj) :=
  ∃ i n x, V.mem i I ∧ V.mem i j ∧ V.mem n V.omega ∧ V.mem x K ∧
    V.app (V.app (V.app A i) n) x = y

theorem TrialIndex.system (std : StandardApp V) (pack : TrialIndex V K L I b a A)
    (sm : V.AtMost I V.omega) (bits : V.AtMost L V.omega)
    (pair : V.Product V.omega V.omega K) (ord : ∀ i, V.mem i I → V.Ordinal i) :
    ∃ h, TrialSystem V K L I h A := by
  obtain ⟨sb,sa,ma,inj⟩ := pack
  have ok (i) (mi : V.mem i I) := (sa _).mp (ma.2 _ mi).1
  have view (i) (mi : V.mem i I) (n) (mn : V.mem n V.omega) :=
    (sb _).mp ((ok _ mi).2 _ mn).1
  obtain ⟨R,rr⟩ := V.relate I (V.power L) (push L (push K (push I (V.env A))))
    (fun z => ∀ y, V.mem y (z 1) ↔ V.mem y (z 2) ∧
      EarlierBit V (z 3) (z 4) (z 5) (z 0) y) (by unfold EarlierBit;solveTree11121 std)
  obtain ⟨h,mh,ev⟩ := select rr (by
    intro j _
    obtain ⟨U,hu⟩ := V.cut L (push K (push I (push A (V.env j))))
      (fun z => EarlierBit V (z 1) (z 2) (z 3) (z 4) (z 0))
      (by unfold EarlierBit;solveTree11121 std)
    exact ⟨U,(V.laws.power_spec _ _).mpr (fun _ m => ((hu _).mp m).1),hu⟩)
  have read (j) (mj : V.mem j I) (y) :
      V.mem y (V.app h j) ↔ V.mem y L ∧ EarlierBit V K I A j y := ev _ mj _
  refine ⟨h,sm,bits,⟨_,mh⟩,⟨_,ma⟩,⟨ord,?_⟩,?_,?_⟩
  · intro i j mi mj ij y my
    obtain ⟨m,u,n,x,mu,ui,mn,mx,e⟩ := (read i mi _).mp my
    exact (read j mj _).mpr ⟨m,u,n,x,mu,(ord _ mj).1 _ ij _ ui,mn,mx,e⟩
  · intro i mi
    refine ⟨pair,fun _ m => ((read i mi _).mp m).1,⟨_,ok _ mi⟩,
      trials_fresh std (fun n mn => ⟨view _ mi n mn,?_⟩) ?_,?_⟩
    · intro x y mx my e
      exact (inj i i n n x y mi mi mn mn mx my e).2.2
    · intro n m x y mn mm mx my e
      exact (inj i i n m x y mi mi mn mm mx my e).2.1
    intro n x mn mx m
    obtain ⟨_,j,t,y,mj,ji,mt,my,e⟩ := (read i mi _).mp m
    exact not_self V i ((inj j i t n y x mj mi mt mn my mx e).1 ▸ ji)
  intro i j mi mj ij n x mn mx
  exact (read _ mj _).mpr ⟨((view _ mi _ mn).2 _ mx).1,i,n,x,mi,ij,mn,mx,rfl⟩

theorem trial_system (std : StandardApp V) (sm : V.AtMost I V.omega)
    (pair : V.Product V.omega V.omega K) (ord : ∀ i, V.mem i I → V.Ordinal i) :
    ∃ b a A h, TrialIndex V K V.omega I b a A ∧ TrialSystem V K V.omega I h A := by
  obtain ⟨b,a,A,pack⟩ := packing std sm pair
  obtain ⟨h,sys⟩ := pack.system std sm (V.refl_bound _) pair ord
  exact ⟨b,a,A,h,pack,sys⟩

end
end IU11121.Spectra.FreshRows
