import IU641Arity
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


/-- The remaining shared lift specializes to bijections onto internal
subsets of the tail quotient. -/
def LiftSource (M : Model.{u}) :=
  ∀ B I, M.sub B (X1 M) → Bijection M I (X1 M) B → ∃ U D f, LiftData M I U D f

/-- Finite prefixes for the unmarked singleton chart of all rows. -/
def SingleSource (M : Model.{u}) :=
  ∀ U D, GridTests M U D → ∃ P m, Singletons M D P m

/-- Stages of the E₁-specific compact fusion. -/
def SquareSource (M : Model.{u}) :=
  ∀ F, Reduction1 M F → ∃ P m k s, Squares M F P m k s

/-- All marked finite-stage batches needed for both X₃ arguments. -/
def BatchSource (M : Model.{u}) :=
  ∀ R, M.mem R (grid M) → (∀ k, DenseCode M (arr M R k)) → ∃ P m, Batches M R P m

theorem x1_from_geometry (l : LiftSource M) (t : SingleSource M) (b : SquareSource M) :
    (∃ J, FixedJ M (X1 M) J) ∧ (∃ F, OrderedWitness M (X1 M) F) := by
  obtain ⟨J,g,c⟩ := x1_fusion M
  have h : FixedJ M (X1 M) J := by
    refine ⟨g,?_⟩
    rintro B ⟨s,I,i⟩
    obtain ⟨U,D,f,a⟩ := l _ _ s i
    obtain ⟨P,m,p⟩ := t _ _ a.1
    obtain ⟨F,r,e⟩ := lift_reduction i a p
    obtain ⟨A,w,k,u,v⟩ := b F r
    exact c B F A w k u s r.1 r.2.1 e v
  exact ⟨⟨J,h⟩,order_witness h⟩

theorem batch_reader (b : BatchSource M) : MarkedReader M := by
  intro R g h
  obtain ⟨P,m,a⟩ := b _ g h
  obtain ⟨F,t,_⟩ := a.finish
  exact ⟨F,t⟩

theorem positive_from_batches (ad : AD M) (b : BatchSource M) :
    Unary M (X3 M) ∧ Binary M (X3 M) :=
  (binary_from_reader ad (batch_reader b)).symm

theorem x3_from_batches (ad : AD M) (b : BatchSource M) (j : ∃ J, FixedJ M (Q M) J) :
    (∃ F, FixedJ M (X3 M) F) ∧ Unary M (X3 M) ∧ Binary M (X3 M) ∧ Threshold3 M (X3 M) := by
  obtain ⟨J,h⟩ := j
  exact x3_threshold ad (batch_reader b) h

/-- Target proposition only. No instance of this proposition is asserted. -/
def CM203 (M : Model.{u}) :=
  (∃ J, FixedJ M (X1 M) J) ∧ (∃ J, FixedJ M (X3 M) J) ∧
    Unary M (X3 M) ∧ Binary M (X3 M) ∧ Threshold3 M (X3 M)

end IU641.FO
