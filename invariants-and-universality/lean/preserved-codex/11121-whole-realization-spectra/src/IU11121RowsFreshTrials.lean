import IU11121RowsTrialEscape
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

open IU11121 (PosRat RatLT)
variable {z₀ z₁ l₀ r₀ l₁ r₁ l₂ r₂ : V.obj}

variable {d₀ d₁ w₀ w₁ U₀ U₁ : V.obj}

variable {b' c' g' : V.obj}

def FreshTrials (V : ZFCModel.{0}) (J L f : V.obj) :=
  (∀ n, V.mem n V.omega → V.Map (V.app f n) J L ∧ V.InjOn (V.app f n) J) ∧
  ∀ K, FiniteSubset V.toSets K L → ∃ n, V.mem n V.omega ∧
    ∀ i, V.mem i J → ¬ V.mem (V.app (V.app f n) i) K

theorem trials_fresh (std : StandardApp V)
    (view : ∀ n, V.mem n V.omega → V.Map (V.app f n) J L ∧ V.InjOn (V.app f n) J)
    (apart : ∀ n m i j, V.mem n V.omega → V.mem m V.omega → V.mem i J → V.mem j J →
      V.app (V.app f n) i = V.app (V.app f m) j → n = m) :
    FreshTrials V J L f := by
  refine ⟨view,?_⟩
  intro K fin
  by_contra bad
  obtain ⟨R,rr⟩ := V.relate V.omega K (push f (V.env J))
    (fun z => ∃ i, V.mem i (z 3) ∧ V.app (V.app (z 2) (z 0)) i = z 1) (by solveTree11121 std)
  have small : V.AtMost V.omega K := by
    apply disjoint_codes rr
    · intro n mn
      by_contra no
      exact bad ⟨n,mn,fun i mi h => no ⟨_,h,i,mi,rfl⟩⟩
    rintro n m _ mn mm _ ⟨i,mi,e⟩ ⟨j,mj,d⟩
    exact apart n m i j mn mm mi mj (e.trans d.symm)
  obtain ⟨n,mn,eq⟩ := finite_of_bound small fin.2
  obtain ⟨a,ma,inj,_⟩ := eq
  exact smaller (M:=V) V.omega_card mn ⟨a,ma,inj⟩

theorem fresh_controls (sp : Space V L Z) (sx : Space V J X)
    (ln : Lens V L Z J X h p) (rd : IU11121.Pre V.toSets Z p A E)
    (away : ∀ i, V.mem i J → ¬ V.mem (V.app h i) K) :
    ∃ H, V.sub H L ∧ IU11121.Disjoint V.toSets K H ∧ Controls V Z E H := by
  obtain ⟨H,df⟩ := difference V.laws L K
  refine ⟨H,fun _ m => ((df _).mp m).1,fun _ t m => ((df _).mp m).2 t,?_⟩
  intro w y mw my eq
  have e : V.app p w = V.app p y := by
    apply V.map_ext ((sx _).mp (ln.mp.2 _ mw).1) ((sx _).mp (ln.mp.2 _ my).1)
    intro i mi
    rw [ln.view w mw i mi,ln.view y my i mi]
    have m := (ln.mh.2 _ mi).1
    exact map_at ((sp _).mp mw) ((eq _ _ ((df _).mpr ⟨m,away _ mi⟩)).mpr
      (((sp _).mp my).2 _ m).2)
  rw [rd,rd,e,and_iff_right mw,and_iff_right my]

end
end IU11121.Spectra.FreshRows
