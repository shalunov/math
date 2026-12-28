import IU11121RowsOutputRead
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

variable {book' : ScaleBook it} {gi : Generic it.order G₀}

theorem wide_bound [Countable V.obj] (book : ScaleBook it) (gch : V.GCH)
    (alph : StemAlphabet V A) (sx : V.AtMost X V.omegaOne) (φ ψ : Formula)
    (B τ : V.obj) (mk : V.mem K V.omegaTwo) :
    ∃ b, V.mem b V.omegaTwo ∧ CoversAssertions it book φ ψ B A X τ K b := by
  obtain ⟨r,h⟩ := V.relate X V.omegaTwo
    (push V.omegaTwo (push book.conditions (push book.edges (push it.presentation.carrier
      (push B (push A (push K (push it.presentation.edges (V.env τ)))))))))
    (fun s => ∀ z, IndexedTag V φ (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) z →
      DecidedBy V ψ (s 5) (s 9) (s 10) z (s 0) (s 1))
    (by repeat' first | apply indexedTagD | apply decidedD | apply D.every | apply D.imp)
  change V.Rel X V.omegaTwo r (fun x b => ∀ z, IndexedTag V φ V.omegaTwo book.conditions
    book.edges it.presentation.carrier B A K z →
    DecidedBy V ψ it.presentation.carrier it.presentation.edges τ z x b) at h
  obtain ⟨f,mf,ev⟩ := select h (by
    intro x _
    obtain ⟨b,mb,d⟩ := decision_bound book gch alph (finite_small (fin_single V x)) φ ψ B τ mk
    exact ⟨b,mb,fun _ t => d _ _ t ((singleton_iff V.laws _ _).mpr rfl)⟩)
  have one := next_inf (V:=V) ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec
  obtain ⟨b,mb,bd⟩ := bounded_next one V.laws.omegaTwo_spec sx mf
  exact ⟨b,mb,fun _ _ tag mx => (ev _ mx _ tag).enlarge
    ((ord_mem V.laws.omegaTwo_spec.1.1 mb).1 _ (bd _ mx))⟩

theorem wide_map [Countable V.obj] (book : ScaleBook it) (gch : V.GCH)
    (alph : StemAlphabet V A) (sx : V.AtMost X V.omegaOne) (φ ψ : Formula) (B τ : V.obj) :
    ∃ f, V.Map f V.omegaTwo V.omegaTwo ∧
      ∀ K, V.mem K V.omegaTwo → CoversAssertions it book φ ψ B A X τ K (V.app f K) := by
  obtain ⟨r,h⟩ := V.relate V.omegaTwo V.omegaTwo
    (push V.omegaTwo (push book.conditions (push book.edges (push it.presentation.carrier
      (push B (push A (push X (push it.presentation.edges (V.env τ)))))))))
    (fun s => ∀ z x, IndexedTag V φ (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) z →
      V.mem x (s 8) → DecidedBy V ψ (s 5) (s 9) (s 10) z x (s 1))
    (by repeat' first | apply indexedTagD | apply decidedD | apply D.every | apply D.imp | apply D.atom)
  change V.Rel V.omegaTwo V.omegaTwo r (CoversAssertions it book φ ψ B A X τ) at h
  exact select h (fun _ mk => wide_bound book gch alph sx φ ψ B τ mk)

end
end IU11121.Spectra.FreshRows
