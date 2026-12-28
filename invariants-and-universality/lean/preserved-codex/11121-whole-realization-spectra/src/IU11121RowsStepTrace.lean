import IU11121RowsEmbeddedStep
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

variable {gen : Generic D₀.order G₀}

theorem EmbeddedStep.reflected [Countable V.obj] (s : EmbeddedStep D₀ G₀ gen i .star)
    {K X b c g μ Y H : (extension s.stage s.pref).obj}
    {K' X' Y' b' c' g' μ' p' q' H' : (extension D₀.presentation gen).obj}
    (sq : ProdSet (extension s.stage s.pref).toSets (extension s.stage s.pref).two
      (extension s.stage s.pref).omega K)
    (law : Data (extension s.stage s.pref) K X b c g μ)
    (sy : Space (extension s.stage s.pref) (extension s.stage s.pref).omega Y)
    (tail : CarriesFull (extension s.tree s.coordinate) (extension D₀.presentation gen)
      s.after (extension s.tree s.coordinate).omega)
    (sq' : ProdSet (extension D₀.presentation gen).toSets (extension D₀.presentation gen).two
      (extension D₀.presentation gen).omega K')
    (sx' : Space (extension D₀.presentation gen) K' X')
    (out : Data (extension D₀.presentation gen) (extension D₀.presentation gen).omega Y' b' c' g' μ')
    (left' : Axis (extension D₀.presentation gen) K' X' Y' (extension D₀.presentation gen).empty p')
    (right' : Axis (extension D₀.presentation gen) K' X' Y' (extension D₀.presentation gen).one q')
    (sub : (extension s.stage s.pref).sub H X)
    (full : MeetsPositive (extension s.stage s.pref) b μ H)
    (part : ∀ w, (extension s.stage s.pref).mem w H →
      (extension D₀.presentation gen).mem (s.before w) H') :
    let W := extension D₀.presentation gen
    ∃ f, Meas W.toSets Y' b' Y' b' f ∧
      ∀ B, IU11121.Positive W.toSets b' μ' B →
        ∃ w, W.mem w H' ∧ W.mem (W.app p' w) B ∧ W.app q' w = W.app f (W.app p' w) := by
  let M := extension s.stage s.pref
  let N := extension s.tree s.coordinate
  let := extension_countable s.stage s.pref
  obtain ⟨p,left⟩ := axis_map law.alg.1 sy sq ((two_iff M.laws _).mpr (.inl rfl))
  obtain ⟨q,right⟩ := axis_map law.alg.1 sy sq ((two_iff M.laws _).mpr (.inr rfl))
  obtain ⟨A,B,C,E,F,mid⟩ := Data.for_bits N N.omega
  obtain ⟨f,_,portable,test⟩ := single_graph (normalized s.stage s.pref) s.scale s.tree
    s.coordinate sq law sy left right mid
  apply reflected_trace (normalized s.tree s.coordinate) (normalized D₀.presentation gen)
    (ground_change s.tree s.coordinate) s.tail sq law.alg.1 sy left right mid portable
    test tail sq' sx' out left' right' sub full
  intro w mw
  rw [s.commutes]
  exact part _ mw

theorem star_step [Countable V.obj] (g₀ : Generic D₀.order G₀) (mi : V.mem i J)
    (star : ¬ V.mem i Z) : Nonempty (EmbeddedStep D₀ G₀ g₀ i .star) := by
  simpa only [Forcing.kind,ite_eq_right star] using embedded_step g₀ mi

theorem random_step [Countable V.obj] (g₀ : Generic D₀.order G₀) (mi : V.mem i J)
    (rnd : V.mem i Z) : Nonempty (EmbeddedStep D₀ G₀ g₀ i .random) := by
  simpa only [Forcing.kind,ite_eq_left rnd] using embedded_step g₀ mi

end
end IU11121.Spectra.FreshRows
