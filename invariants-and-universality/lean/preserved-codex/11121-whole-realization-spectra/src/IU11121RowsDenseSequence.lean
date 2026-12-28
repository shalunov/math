import IU11121RowsWideDecisions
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

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

theorem predense_hit (P : Presentation O) (g₀ : Generic O G₀) (gp : p ∈ G₀) (pr : PredenseBelow O p B) :
    ∃ s ∈ G₀, V.mem s B := by
  obtain ⟨D,r⟩ := V.cut P.carrier (push B (V.env P.edges))
    (fun z => ∃ w, V.mem w (z 1) ∧ V.atPair (z 2) (z 0) w) (by sets16410)
  obtain ⟨s,gs,ms⟩ := meet_below (D:=D) g₀ gp (by
    intro v vp
    obtain ⟨w,z,mw,zv,zw⟩ := pr v vp
    exact ⟨z,zv,(r _).mpr ⟨(P.valid _).mpr zv.1,w,mw,(P.edge _ _).mpr zw⟩⟩)
  obtain ⟨w,mw,sw⟩ := ((r _).mp ms).2
  exact ⟨w,g₀.weaker _ gs _ ((P.edge _ _).mp sw),mw⟩

theorem restrict_sequence (P : Presentation O) (mx : V.Map X V.omega Y)
    (dense : ∀ n, V.mem n V.omega → DenseBelow O r (V.app X n))
    (pr : Forcing.Refines O p r) :
    ∃ Z, V.Map Z V.omega (V.power P.carrier) ∧
      ∀ n, V.mem n V.omega → V.sub (V.app Z n) (V.app X n) ∧
        DenseBelow O p (V.app Z n) := by
  obtain ⟨R,rr⟩ := V.relate V.omega (V.power P.carrier) (push X (push P.edges (V.env p)))
    (fun z => ∃ D, V.atPair (z 2) (z 0) D ∧ V.sub (z 1) D ∧
      EdgeDense V (z 3) (z 4) (z 1)) (by unfold EdgeDense;sets16410)
  obtain ⟨Z,mz,ev⟩ := select rr (by
    intro n mn
    obtain ⟨E,s,d⟩ := dense_restriction P (dense _ mn) pr
    exact ⟨E,(V.laws.power_spec _ _).mpr (fun _ m => (P.valid _).mpr (d.1 _ m).1),_,
      (mx.2 _ mn).2,s,(edge_dense P).mpr d⟩)
  refine ⟨Z,mz,?_⟩
  intro n mn
  obtain ⟨D,h,s,k⟩ := ev _ mn
  obtain rfl := map_at mx h
  exact ⟨s,(edge_dense P).mp k⟩

end
end IU11121.Spectra.FreshRows
