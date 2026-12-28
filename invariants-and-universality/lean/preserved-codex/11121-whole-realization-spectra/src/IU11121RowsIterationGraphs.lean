import IU11121RowsFullTail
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

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

variable [Countable V.obj] {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

open IU11121 (ProdSet)

theorem iteration_graphs (it : MeasuredIteration V Z V.omegaTwo) (std : StandardApp V)
    (gch : V.GCH) (split : Forcing.Split V.toSets Z) (gen : Generic it.order G₀)
    {K X b c g μ Y e t u ν p q : (FinalModel gen).obj}
    (sq : ProdSet (FinalModel gen).toSets (FinalModel gen).two (FinalModel gen).omega K)
    (P : Data (FinalModel gen) K X b c g μ)
    (Q : Data (FinalModel gen) (FinalModel gen).omega Y e t u ν)
    (left : Axis (FinalModel gen) K X Y (FinalModel gen).empty p)
    (right : Axis (FinalModel gen) K X Y (FinalModel gen).one q) :
    FullGraphs (FinalModel gen) X b μ Y e ν p q := by
  intro H _ full
  obtain ⟨i,mi,_,_,s,J,sq',refl⟩ := plane_reflection it gch split gen sq P Q full
  let M := extension s.stage s.pref
  obtain ⟨X₀,b₀,c₀,f₀,μ₀,law⟩ := Data.for_bits M J
  obtain ⟨Y₀,_,_,_,_,streams⟩ := Data.for_bits M M.omega
  obtain ⟨A,sub,meet,hit⟩ := refl _ _ _ _ _ law
  exact s.reflected sq' law streams.alg.1
    (s.full_tail std (fun _ => internal_limit (second_infinite V)) mi)
    sq P.alg.1 Q left right sub meet hit

end
end IU11121.Spectra.FreshRows
