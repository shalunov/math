import IU11121RowsGapInsertion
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

structure Thresholds (V : ZFCModel.{0}) (I x y f g : V.obj) : Prop where
  numbers : V.Map f I V.omega
  inj : V.InjOn f I
  gaps : GapRun V I f x y V.omega g

theorem thresholds (ord : V.Ordinal J) (sub : V.sub I J) (cnt : V.AtMost I V.omega)
    (px : PosRat V.toSets x) (py : PosRat V.toSets y) (xy : RatLT V.toSets x y) :
    ∃ f g, Thresholds V I x y f g := by
  obtain ⟨f,mf,inj⟩ := cnt
  refine ⟨f,?_⟩
  obtain ⟨g,run⟩ := dependent_history (gapStepD V) (σ:=push I (push f (push x (V.env y))))
    V.omega_ord (by
      intro n mn s hist
      change GapRun V I f x y n s at hist
      obtain ⟨_,ms⟩ := hist.1
      by_cases ex : ∃ i, V.mem i I ∧ V.atPair f i n
      · obtain ⟨i,mi,fi⟩ := ex
        obtain ⟨a,b,gap,ok⟩ := hist.insert ord sub mn mf inj px py xy i
        refine ⟨V.ordered a b,?_⟩
        intro k m e
        obtain rfl := inj _ _ mi m ((map_at mf fi).trans (map_at mf (show V.atPair f k n from e)).symm)
        refine ⟨a,b,rfl,gap,?_⟩
        intro j m q r t mj fj st eq
        change V.atPair f j m at fj
        refine ok _ _ _ mj ?_ ?_
        · rw [map_at mf fj];exact (pair_domain ms st).1
        unfold GapValue
        rw [map_at mf fj,map_at ms st,eq]
      exact ⟨V.empty,fun i mi e => (ex ⟨i,mi,e⟩).elim⟩)
  exact ⟨g,mf,inj,run⟩

theorem Thresholds.value (th : Thresholds V I x y f g) (mi : V.mem i I) :
    ∃ a b, GapValue V f g i a b ∧ RationalGap V x y a b := by
  obtain ⟨a,b,h,l,_⟩ := th.gaps.value V.omega_ord th.numbers mi (th.numbers.2 _ mi).1
  exact ⟨a,b,h,l⟩

theorem Thresholds.rates (th : Thresholds V I x y f g) (mi : V.mem i I)
    (v : GapValue V f g i a b) : RationalGap V x y a b := by
  obtain ⟨_,_,u,gap⟩ := th.value mi
  obtain ⟨rfl,rfl⟩ := v.unique u
  exact gap

theorem Thresholds.lower (th : Thresholds V I x y f g)
    (mi : V.mem i I) (mj : V.mem j I) (ij : V.mem i j)
    (u : GapValue V f g i a b) (v : GapValue V f g j q r) :
    RatLT V.toSets r a :=
  th.gaps.separate V.omega_ord th.numbers th.inj mi mj
    (th.numbers.2 _ mi).1 (th.numbers.2 _ mj).1 u v ij

end
end IU11121.Spectra.FreshRows
