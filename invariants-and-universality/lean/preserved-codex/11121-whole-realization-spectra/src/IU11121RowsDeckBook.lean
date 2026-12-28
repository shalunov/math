import IU11121RowsTraceRead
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

open IU11122 (obs_congr obs_const obs_and obs_or obs_not obs_all obs_some obs_imp)

variable {P₀ Q₁ : V.obj → Prop} {Q₂ Q₃ : V.obj → V.obj → Prop}
variable {p₃ q₃ : Prop} {r₃ : V.obj → Prop}
variable {pt : WindowPoint V W ι J H H₁}

def DeckBook (V : ZFCModel.{0}) (X C R T f E h : V.obj) :=
  ∀ i, V.mem i E → ∀ z, V.mem z X → Deck V C R T f z i (V.app (V.app h i) z)

theorem deck_book (std : StandardApp V) (X C R T f E : V.obj) :
    ∃ h, DeckBook V X C R T f E h := by
  obtain ⟨Y,box⟩ := V.map_space X (V.power C)
  obtain ⟨r,mr⟩ := V.relate E Y (push X (push C (push R (push T (V.env f)))))
    (fun u => ∀ z, V.mem z (u 2) → Deck V (u 3) (u 4) (u 5) (u 6) z (u 0) (V.app (u 1) z))
    (by
      apply D.every;apply D.imp (D.atom V 0 6)
      apply deckFLift std <;> solveTree11121 std)
  obtain ⟨h,_,d⟩ := select mr (by
    intro i _
    obtain ⟨y,my,k⟩ := deck_map std C R T f X i
    exact ⟨y,(box _).mpr my,k⟩)
  exact ⟨h,d⟩

theorem finite_union_alphabet (sm : V.AtMost B V.omega)
    (fin : ∀ x, V.mem x B → FiniteSet V x) :
    ∃ U, V.AtMost U V.omega ∧ ∀ x, V.mem x B → V.sub x U := by
  by_cases ne : ∃ x, V.mem x B
  · obtain ⟨f,mf,onto⟩ := onto_of_small sm ne
    have mf' : V.Map f V.omega (V.power (V.sUnion B)) := by
      refine ⟨mf.1,?_⟩
      intro i mi
      exact ⟨(V.laws.power_spec _ _).mpr (fun y m =>
        (V.laws.union_spec _ _).mpr ⟨_,(mf.2 i mi).1,m⟩),(mf.2 i mi).2⟩
    obtain ⟨U,_,su,k⟩ := union_bound (V:=V) ⟨V.omega_card,.inl rfl⟩ (fun _ m => m)
      mf' (fun _ m => finite_small (fin _ (mf.2 _ m).1))
    refine ⟨U,su,?_⟩
    intro x mx
    obtain ⟨i,mi,rfl⟩ := onto _ mx
    exact k _ mi
  exact ⟨B,sm,fun x m => False.elim (ne ⟨x,m⟩)⟩

structure WalkTests (V : ZFCModel.{0}) (K J X b C E A h S U : V.obj) : Prop where
  active : V.AtMost E V.omega
  alphabet : V.AtMost C V.omega
  dom : ∀ s, V.mem s S ↔ Dom V.toSets C s
  stems : V.AtMost S V.omega
  digits : V.AtMost U V.omega
  small : V.AtMost J V.omega
  deck : ∀ i, V.mem i E → ObservedDeck V X b C (V.app h i)
  row : ∀ i, V.mem i E → WalkingRows V K J (V.app A i)

theorem walk_tests (std : StandardApp V) (law : Data V J X b c g μ)
    (sm : V.AtMost J V.omega) (tr : SmallTrace V I B T)
    (fin : ∀ x, V.mem x B → FiniteSet V x) (sb : V.AtMost B V.omega)
    (sc : V.AtMost C V.omega) (se : V.AtMost E V.omega)
    (rows : ∀ i, V.mem i E → WalkingRows V K J (V.app A i))
    (pred : Predicts V X I B C R T A E F f) (book : DeckBook V X C R T f E h) :
    ∃ S U, WalkTests V K J X b C E A h S U ∧ ∀ x, V.mem x B → V.sub x U := by
  obtain ⟨S,ss,dom⟩ := scan_domain sc
  obtain ⟨U,su,sub⟩ := finite_union_alphabet sb fin
  have ev := forecast_measurable std law sm tr fin sc rows pred
  exact ⟨S,U,⟨se,sc,dom,ss,su,sm,fun i mi => observed_deck std law.probability.1 tr
    (fun j m _ => ev j m) sc (book _ mi),rows⟩,sub⟩

end
end IU11121.Spectra.FreshRows
