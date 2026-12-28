import IU11121RowsCloseList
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

variable {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

open IU11121 (Ratio PosRat RatLT Inc FiniteSubset Cylinder Generated Diff UnionSeq)

variable {it : MeasuredIteration V Z V.omegaTwo}

open IU11121 (Meas Pre ProdSet Probability UnionOf)

variable {Z' b' c' g' μ' O₁ a' : W.obj}

theorem AgreesField.up_list (ag : AgreesField V W ι X a a') (h : BaseChange V W ι)
    (std : StandardApp W) (law : Data V J X b c g μ) (law' : Data W (ι J) Z' b' c' g' μ')
    (ma' : W.Map a' W.omega c') (cl : CloseList V X a u S) :
    ∃ A, CloseList W Z' a' (ι u) A := by
  have map := h.map cl.1
  rw [h.omega] at map
  apply list_set std Z' a' _ map
  intro i mi
  have ms := W.laws.infinity.1.2 _ mi
  apply h.local_imp law.alg.1 law'.alg.1
    ((law'.led.1 _).mp (ma'.2 _ (map.2 _ mi).1).1)
    ((law'.led.1 _).mp (ma'.2 _ (map.2 _ ms).1).1)
  intro x mx
  obtain ⟨n,mn,rfl⟩ := h.naturals mi
  have sn := V.laws.infinity.1.2 _ mn
  rw [← h.succ,h.app cl.1 mn,h.app cl.1 sn,ag _ (cl.1.2 _ mn).1 _ mx,
    ag _ (cl.1.2 _ sn).1 _ mx]
  exact cl.2.1 _ mn _

theorem AgreesField.down_list (ag : AgreesField V W ι X a a') (h : BaseChange V W ι)
    (std : StandardApp V) (law : Data V J X b c g μ)
    (ma : V.Map a V.omega c) (ds : CloseList W Z' a' (ι u) A₁) :
    ∃ S, CloseList V X a u S := by
  have mu := ds.1
  rw [← h.omega] at mu
  have map := h.down_map mu
  apply list_set std X a u map
  intro n mn x hit
  have mx := law.sub (law.field (ma.2 _ (map.2 _ mn).1).1) _ hit
  have sn := V.laws.infinity.1.2 _ mn
  have sub := ds.2.1 _ ((h.nat _).mpr mn)
  rw [← h.succ,h.app map mn,h.app map sn] at sub
  exact (ag _ (map.2 _ sn).1 _ mx).mp (sub _ ((ag _ (map.2 _ mn).1 _ mx).mpr hit))

theorem CloseList.near (ds : CloseList V X a u S) (law : Data V J X b c g μ)
    (ma : V.Map a V.omega c) (sub : V.sub H S) (mx : V.mem x X)
    (near : Adherent V J H x) : V.mem x S := by
  refine (ds.2.2 _).mpr ⟨mx,?_⟩
  intro n mn hit
  obtain ⟨_,K,fin,ctl⟩ := (law.led.1 _).mp (ma.2 _ (ds.1.2 _ mn).1).1
  obtain ⟨y,my,eq⟩ := near _ fin
  have st := (ds.2.2 _).mp (sub _ my)
  exact st.2 _ mn ((ctrl_app law.alg.1 fin.1 ctl st.1 mx eq).mpr hit)

end
end IU11121.Spectra.FreshRows
