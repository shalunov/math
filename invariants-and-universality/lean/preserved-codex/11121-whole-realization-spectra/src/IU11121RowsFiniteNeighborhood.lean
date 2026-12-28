import IU11121RowsNeighborhood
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

variable {Z' b' c' g' μ' : W.obj}

theorem BaseChange.bit_space (h : BaseChange V W ι) (sp : Space V J Z)
    (sp' : Space W (ι J) Z') (sz : V.sub S Z) : W.sub (ι S) Z' := by
  intro t mt
  obtain ⟨x,mx,rfl⟩ := (h.members _ _).mp mt
  apply (sp' _).mpr
  rw [← h.two]
  exact h.map ((sp _).mp (sz _ mx))

theorem Neighborhood.measure (nb : Neighborhood V Z S K U) (P : Data V J Z b c g μ)
    (sz : V.sub S Z) (fin : FiniteSubset V.toSets K J) (ta : Table V K S A)
    (sp : Space V K X) :
    V.mem U c ∧ Weight (IU11121.ProductSpace.number V A) (IU11121.ProductSpace.number V X) (V.app μ U) := by
  have uz : V.sub U Z := fun _ h => ((nb _).mp h).1
  have ctl := (nb.control sz).2
  have m := (P.led.1 _).mpr ⟨uz,K,fin,ctl⟩
  have val := value P.alg.1 P.led uz fin ctl (nb.table sz ta) sp
  rw [← P.same m] at val
  exact ⟨m,val⟩

theorem BaseChange.neighborhood_measure (h : BaseChange V W ι)
    (P : Data V J Z b c g μ) (Q : Data W (ι J) Z' b' c' g' μ')
    (sz : V.sub S Z) (fin : FiniteSubset V.toSets K J)
    (nb : Neighborhood V Z S K U) (nb' : Neighborhood W Z' (ι S) (ι K) A₁) :
    W.app μ' A₁ = ι (V.app μ U) := by
  obtain ⟨T,ta⟩ := tabulate V K S
    -- finite tables and their cardinalities agree under this embedding
  obtain ⟨X,sp⟩ := V.map_space K V.two
  have val := (nb.measure P sz fin ta sp).2
  have val' := (nb'.measure Q (h.bit_space P.alg.1 Q.alg.1 sz)
    ⟨(h.sub _ _).mpr fin.1,h.finite fin.2⟩ (h.table fin.2 ta) (h.finite_space fin.2 sp)).2
  have ht : IU11121.ProductSpace.number W (ι T) = h.integer (IU11121.ProductSpace.number V T) :=
    Subtype.ext (h.number (table_small fin.2 ta))
  have hx : IU11121.ProductSpace.number W (ι X) = h.integer (IU11121.ProductSpace.number V X) :=
    Subtype.ext (h.number (IU11121.ProductSpace.finite_space fin.2 sp))
  rw [ht,hx] at val'
  exact weight_unique val' (h.weight (space_pos fin.2 sp) val)

end
end IU11121.Spectra.FreshRows
