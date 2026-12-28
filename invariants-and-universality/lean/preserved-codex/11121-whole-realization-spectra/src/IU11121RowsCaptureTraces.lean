import IU11121RowsLocatedRuns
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

variable {θ : Formula}

def Capture (d : MeasuredIteration V Z J) (book : ScaleBook d) (φ ψ θ : Formula)
    (A U R H K b : V.obj) :=
  ∀ T, (∃ p, V.mem p H ∧ LocatedRun d book φ ψ θ A U R p K T J) →
    ∃ p, V.mem p H ∧ LocatedRun d book φ ψ θ A U R p K T b

theorem capture_traces [Countable V.obj] (d : MeasuredIteration V Z V.omegaTwo)
    (book : ScaleBook d) (fr : MoveFormula .random φ) (fs : MoveFormula .star ψ)
    (cc : AboveFormula θ) (gch : V.GCH) (alph : StemAlphabet V A)
    (U R H : V.obj) (mk : V.mem K V.omegaTwo) :
    ∃ b, V.mem b V.omegaTwo ∧ Capture d book φ ψ θ A U R H K b := by
  obtain ⟨L,sm,letters⟩ := trace_alphabet gch mk alph.1
  have one := next_inf (V:=V) ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec
  have ord := V.laws.omegaTwo_spec.1.1
  obtain ⟨r,rd⟩ := V.relate L V.omegaTwo (push H (push K (push Z (push book.conditions (push book.edges (push book.carriers
    (push book.scales (push d.presentation.edges (push V.omegaTwo (push V.omega
    (push V.empty (push A (push U (V.env R))))))))))))))
    (fun z => (∃ p, V.mem p (z 2) ∧ TraceWitness V φ ψ θ (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) (z 11) (z 12) (z 13) (z 14) (z 15) p (z 3) (z 0) (z 10)) →
      ∃ p, V.mem p (z 2) ∧ TraceWitness V φ ψ θ (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) (z 11) (z 12) (z 13) (z 14) (z 15) p (z 3) (z 0) (z 1))
    (by repeat' first | apply witnessD | apply D.atom | apply D.some | apply D.both | apply D.imp)
  change V.Rel L V.omegaTwo r (fun T b =>
    (∃ p, V.mem p H ∧ LocatedRun d book φ ψ θ A U R p K T V.omegaTwo) →
    ∃ p, V.mem p H ∧ LocatedRun d book φ ψ θ A U R p K T b) at rd
  obtain ⟨f,mf,ev⟩ := select rd (by
    intro T _
    by_cases h : ∃ p, V.mem p H ∧ LocatedRun d book φ ψ θ A U R p K T V.omegaTwo
    · obtain ⟨p,m,w⟩ := h
      obtain ⟨b,mb,k⟩ := w.bounded one V.laws.omegaTwo_spec fr fs cc
      exact ⟨b,mb,fun _ => ⟨p,m,k⟩⟩
    exact ⟨K,mk,fun v => (h v).elim⟩)
  obtain ⟨b,mb,bd⟩ := bounded_next one V.laws.omegaTwo_spec sm mf
  refine ⟨b,mb,?_⟩
  rintro T ⟨p,m,v⟩
  have mt := v.in_alphabet fr fs cc alph (ord_mem ord mk).1 letters
  obtain ⟨q,hq,w⟩ := ev _ mt ⟨p,m,v⟩
  exact ⟨q,hq,w.enlarge ((ord_mem ord mb).1 _ (bd _ mt))⟩

theorem trace_closure [Countable V.obj] (d : MeasuredIteration V Z V.omegaTwo)
    (book : ScaleBook d) (fr : MoveFormula .random φ) (fs : MoveFormula .star ψ)
    (cc : AboveFormula θ) (gch : V.GCH) (alph : StemAlphabet V A)
    (U R H : V.obj) :
    ∃ f, V.Map f V.omegaTwo V.omegaTwo ∧
      ∀ K, V.mem K V.omegaTwo → Capture d book φ ψ θ A U R H K (V.app f K) := by
  obtain ⟨r,rd⟩ := V.relate V.omegaTwo V.omegaTwo (push H (push Z (push book.conditions (push book.edges (push book.carriers
    (push book.scales (push d.presentation.edges (push V.omegaTwo (push V.omega
    (push V.empty (push A (push U (V.env R)))))))))))))
    (fun z => ∀ T, (∃ p, V.mem p (z 2) ∧ TraceWitness V φ ψ θ (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) (z 11) (z 12) (z 13) (z 14) p (z 0) T (z 9)) →
      ∃ p, V.mem p (z 2) ∧ TraceWitness V φ ψ θ (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) (z 11) (z 12) (z 13) (z 14) p (z 0) T (z 1))
    (by repeat' first | apply witnessD | apply D.atom | apply D.some |
          apply D.both | apply D.imp | apply D.every)
  change V.Rel V.omegaTwo V.omegaTwo r (Capture d book φ ψ θ A U R H) at rd
  exact select rd (fun _ m => capture_traces d book fr fs cc gch alph U R H m)

end
end IU11121.Spectra.FreshRows
