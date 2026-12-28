import IU11121RowsDecidedBy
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

variable {it : MeasuredIteration V Z V.omegaTwo}

def CoversAssertions (it : MeasuredIteration V Z V.omegaTwo) (book : ScaleBook it)
    (φ ψ : Formula) (B A X τ K b : V.obj) :=
  ∀ z x, IndexedTag V φ V.omegaTwo book.conditions book.edges it.presentation.carrier B A K z →
    V.mem x X → DecidedBy V ψ it.presentation.carrier it.presentation.edges τ z x b

theorem decision_bound [Countable V.obj] (book : ScaleBook it) (gch : V.GCH)
    (alph : StemAlphabet V A) (sx : V.AtMost X V.omega) (φ ψ : Formula)
    (B τ : V.obj) (mk : V.mem K V.omegaTwo) :
    ∃ b, V.mem b V.omegaTwo ∧ CoversAssertions it book φ ψ B A X τ K b := by
  let P := it.presentation
  obtain ⟨L,cat⟩ := catalogue V φ V.omegaTwo book.conditions book.edges P.carrier B A K
  have one := next_inf (V:=V) ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec
  obtain ⟨Y,pr⟩ := V.cartesian L X
  have sm := prod_size one pr (cat.small gch mk alph.1) (ZFCModel.trans sx (small_omega one))
  obtain ⟨r,h⟩ := V.relate Y V.omegaTwo (push P.carrier (push P.edges (V.env τ)))
    (fun s => ∃ z x, s 0 = V.ordered z x ∧
      DecidedBy V ψ (s 2) (s 3) (s 4) z x (s 1))
    (by repeat' first | apply decidedD | apply D.some | apply D.both | apply D.orderedEq)
  change V.Rel Y V.omegaTwo r (fun y b => ∃ z x,
    y = V.ordered z x ∧ DecidedBy V ψ P.carrier P.edges τ z x b) at h
  obtain ⟨f,mf,ev⟩ := select h (by
    intro y my
    obtain ⟨z,x,_,_,rfl⟩ := (pr y).mp my
    obtain ⟨b,m,d⟩ := decided_by (it:=it) (measured_chain_condition gch it) ψ τ z x
    exact ⟨b,m,z,x,rfl,d⟩)
  obtain ⟨b,mb,bd⟩ := bounded_next one V.laws.omegaTwo_spec sm mf
  refine ⟨b,mb,?_⟩
  intro z x tag mx
  have m := (pr _).mpr ⟨z,x,(cat _).mpr tag,mx,rfl⟩
  obtain ⟨u,v,e,d⟩ := ev _ m
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
  exact d.enlarge ((ord_mem V.laws.omegaTwo_spec.1.1 mb).1 _ (bd _ m))

theorem decision_map [Countable V.obj] (book : ScaleBook it) (gch : V.GCH)
    (alph : StemAlphabet V A) (sx : V.AtMost X V.omega) (φ ψ : Formula) (B τ : V.obj) :
    ∃ f, V.Map f V.omegaTwo V.omegaTwo ∧
      ∀ K, V.mem K V.omegaTwo → CoversAssertions it book φ ψ B A X τ K (V.app f K) := by
  obtain ⟨r,h⟩ := V.relate V.omegaTwo V.omegaTwo
    (push V.omegaTwo (push book.conditions (push book.edges (push it.presentation.carrier
      (push B (push A (push X (push it.presentation.edges (V.env τ)))))))))
    (fun s => ∀ z x, IndexedTag V φ (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) z →
      V.mem x (s 8) → DecidedBy V ψ (s 5) (s 9) (s 10) z x (s 1))
    (by repeat' first | apply indexedTagD | apply decidedD | apply D.every | apply D.imp | apply D.atom)
  change V.Rel V.omegaTwo V.omegaTwo r (CoversAssertions it book φ ψ B A X τ) at h
  exact select h (fun _ mk => decision_bound book gch alph sx φ ψ B τ mk)

end
end IU11121.Spectra.FreshRows
