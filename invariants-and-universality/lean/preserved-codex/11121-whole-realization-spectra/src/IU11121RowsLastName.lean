import IU11121RowsLastCell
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

theorem last_name [Countable V.obj] (P : Presentation O) (hp : O.valid p)
    (code : AnswerCode LastAnswer φ) (f i a : V.obj) :
    ∃ n, CompactName V P.carrier a n ∧
      Answers V φ P.carrier P.edges p (V.ordered f i) n a := by
  have c : UniversalCode (fun M s => LastAnswer M (s 3) (s 2) (s 0) (s 1)) := by
    unfold LastAnswer LastCell
    repeat' first | apply UniversalCode.valuedC | apply UniversalCode.subset |
      apply UniversalCode.entry | apply UniversalCode.eqT | apply UniversalCode.index |
      apply UniversalCode.opair | apply UniversalCode.every | apply UniversalCode.imp |
      apply UniversalCode.some | apply UniversalCode.both | apply UniversalCode.iff |
      apply UniversalCode.atom | apply UniversalCode.memT | apply UniversalCode.om
  obtain ⟨H,lh⟩ := filter_label V P.carrier
  obtain ⟨u,ck⟩ := labels_total V P.carrier (V.ordered f i)
  have v (G) (g : Generic O G) : g.name H = filterObj P g :=
    (lh.read P g).unique (show ContainsFilter V (extension P g) (check P g) G
      (filterObj P g) from filter_mem P g)
  obtain ⟨x,ans⟩ := supply_name P p c (push a (push u (V.env H))) (by
    intro G g _
    change ∃ q, LastAnswer (extension P g) (g.name H) (g.name u) q (g.name a)
    rw [v,← check_eq P g ck]
    let T (q : g.Domain) := ∀ z, g.mem z q ↔ LastCell (extension P g) (filterObj P g)
      (check P g f) (check P g i) z
    by_cases h : ∃ q, T q
    · obtain ⟨q,m⟩ := h
      exact ⟨q,(last_answer_iff P g).mpr fun _ _ t => extensional P g _ _
        fun z => (m z).trans (t z).symm⟩
    exact ⟨g.name a,(last_answer_iff P g).mpr fun t _ ht => (h ⟨t,ht⟩).elim⟩)
  obtain ⟨n,cmp,eq⟩ := compact_name P a x
  refine ⟨n,cmp,(answers_iff P hp code).mpr ?_⟩
  intro G g gp
  have m : LastAnswer (extension P g) (g.name H) (g.name u) (g.name x) (g.name a) := ans G g gp
  rw [v,← check_eq P g ck] at m
  apply (last_answer_iff P g).mpr
  intro t mt ht
  have e := (last_answer_iff P g).mp m t mt ht
  exact (eq G g (e.symm ▸ mt)).trans e

def LastName (V : ZFCModel.{0}) (φ : Formula) : GroundRelation V :=
  fun σ i n => ∃ c e a x, V.atPair (σ 0) i c ∧ V.atPair (σ 1) i e ∧ V.atPair (σ 2) i a ∧
    x = V.ordered (σ 3) i ∧ CompactName V c a n ∧ Answers V φ c e (σ 4) x n a

theorem lastNameD (V : ZFCModel.{0}) (φ : Formula) :
    InternallyCodedRelation V (LastName V φ) := by
  intro idx i n
  unfold LastName
  repeat' first | apply compactD | apply answersD | apply D.orderedEq |
    apply D.atPair | apply D.some | apply D.both

end
end IU11121.Spectra.FreshRows
