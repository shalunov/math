import IU11121RowsFilterLabel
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

def AnswerCode (R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop)
    (φ : Formula) :=
  ∀ (M : ZFCModel.{0}), StandardApp M → ∀ s, φ.holds M.mem s ↔ R₀ M (s 3) (s 2) (s 1) (s 0)

def Answers (V : ZFCModel.{0}) (φ : Formula) (C E p X q w : V.obj) :=
  ∃ H u, FilterLabel V C H ∧ Checked V C X u ∧
    Interpret V E (push w (push q (push u (V.env H)))) (stableSentence φ) p

theorem answersD (V : ZFCModel.{0}) (φ : Formula) (C E p X q w : ℕ) :
    V.D (fun s => Answers V φ (s C) (s E) (s p) (s X) (s q) (s w)) := by
  unfold Answers
  apply D.some
  apply D.some
  apply D.both
  · apply filterLabelD
  apply D.both
  · apply dChecked
  refine (dInterpret V (stableSentence φ) (E+2) (p+2)
    (push (w+2) (push (q+2) (push 0 (fun _ => 1))))).congr ?_
  intro s
  have e : (fun i => s (push (w+2) (push (q+2) (push 0 (fun _ => 1))) i)) =
      push (s (w+2)) (push (s (q+2)) (push (s 0) (V.env (s 1)))) := by
    funext i
    rcases i with _|_|_|i <;> rfl
  rw [e]

theorem answers_iff [Countable V.obj] (P : Presentation O) (hp : O.valid p)
    (code : AnswerCode R₀ φ) :
    Answers V φ P.carrier P.edges p X q w ↔
      ∀ G (g : Generic O G), p ∈ G →
        R₀ (extension P g) (filterObj P g) (check P g X) (g.name q) (g.name w) := by
  have work (H u) (lh : FilterLabel V P.carrier H) (ck : Checked V P.carrier X u) :
      Interpret V P.edges (push w (push q (push u (V.env H)))) (stableSentence φ) p ↔
      ∀ G (g : Generic O G), p ∈ G →
        R₀ (extension P g) (filterObj P g) (check P g X) (g.name q) (g.name w) := by
    rw [always_iff P hp]
    refine forall_congr' fun G => forall_congr' fun g => forall_congr' fun _ => ?_
    rw [← (lh.read P g).unique (show ContainsFilter V (extension P g) (check P g) G
      (filterObj P g) from filter_mem P g),check_eq P g ck]
    exact code _ (normalized P g) _
  constructor
  · rintro ⟨H,u,lh,ck,h⟩
    exact (work _ _ lh ck).mp h
  intro h
  obtain ⟨H,lh⟩ := filter_label V P.carrier
  obtain ⟨u,ck⟩ := labels_total V P.carrier X
  exact ⟨H,u,lh,ck,(work _ _ lh ck).mpr h⟩

theorem produce_answers [Countable V.obj] (P : Presentation O) (hp : O.valid p)
    (code : AnswerCode R₀ φ) (total : ∀ G (g : Generic O G), p ∈ G →
      ∃ q w, R₀ (extension P g) (filterObj P g) (check P g X) q w) :
    ∃ q w, Answers V φ P.carrier P.edges p X q w := by
  obtain ⟨H,lh⟩ := filter_label V P.carrier
  obtain ⟨u,ck⟩ := labels_total V P.carrier X
  have v (G) (g : Generic O G) : g.name H = filterObj P g :=
    (lh.read P g).unique (show ContainsFilter V (extension P g) (check P g) G
      (filterObj P g) from filter_mem P g)
  have cw : UniversalCode (fun M s => R₀ M (s 3) (s 2) (s 1) (s 0)) := ⟨φ,code⟩
  have cq : UniversalCode (fun M s => ∃ w, R₀ M (s 2) (s 1) (s 0) w) := by
    apply UniversalCode.some
    exact cw
  let σ := push u (V.env H)
  obtain ⟨q,hq⟩ := supply_name P p cq σ (by
    intro G g pg
    change ∃ q w, R₀ (extension P g) (g.name H) (g.name u) q w
    rw [v,← check_eq P g ck]
    exact total _ g pg)
  obtain ⟨w,hw⟩ := supply_name P p cw (push q σ) (fun G g pg => hq G g pg)
  refine ⟨q,w,(answers_iff P hp code).mpr ?_⟩
  intro G g pg
  rw [← v G g,check_eq P g ck]
  exact hw G g pg

end
end IU11121.Spectra.FreshRows
