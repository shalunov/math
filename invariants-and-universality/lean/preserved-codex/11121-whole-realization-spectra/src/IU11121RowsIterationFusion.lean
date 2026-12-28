import IU11121RowsCoordinateLimit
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
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

theorem iteration_fusion [Countable V.obj] (run : IterationRun D₀ book f) :
    ∃ s, D₀.order.valid s ∧
      (∀ i, Dom V.toSets s i ↔ ∃ n : Iℕ V, Dom V.toSets (V.app f n.val) i) ∧
      ∀ n : Iℕ V, Forcing.Refines D₀.order s (V.app f n.val) := by
  obtain ⟨X,mf⟩ := run.1
  obtain ⟨F,hF⟩ := V.cut X (push f (V.env V.omega))
    (fun z => ∃ n, V.mem n (z 2) ∧ V.atPair (z 1) n (z 0)) (by sets16410)
  have rangeF (p) : V.mem p F ↔ ∃ n : Iℕ V, p = V.app f n.val := by
    constructor
    · intro mp
      obtain ⟨n,mn,v⟩ := ((hF _).mp mp).2
      exact ⟨⟨n,mn⟩,(map_at mf v).symm⟩
    rintro ⟨n,rfl⟩
    exact (hF _).mpr ⟨(mf.2 _ n.num).1,_,n.num,(mf.2 _ n.num).2⟩
  have sm : V.AtMost F V.omega := image_small mf (V.refl_bound _) (by
    intro p mp
    obtain ⟨n,rfl⟩ := (rangeF _).mp mp
    exact ⟨_,n.num,rfl⟩)
  have valid (p) (mp : V.mem p F) : D₀.order.valid p := by
    obtain ⟨n,rfl⟩ := (rangeF _).mp mp
    exact run.2.1 n
  obtain ⟨s,dom,all⟩ := countable_lower D₀ sm valid
    (fun _ mi h _ g a => coordinate_limit run rangeF mi h g a)
  have le (n : Iℕ V) := all _ ((rangeF _).mpr ⟨n,rfl⟩)
  refine ⟨s,(le 0).1,fun i => (dom i).trans ⟨?_,?_⟩,le⟩
  · rintro ⟨p,mp,d⟩
    obtain ⟨n,rfl⟩ := (rangeF _).mp mp
    exact ⟨n,d⟩
  rintro ⟨n,d⟩
  exact ⟨_,(rangeF _).mpr ⟨n,rfl⟩,d⟩

end
end IU11121.Spectra.FreshRows
