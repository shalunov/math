import IU11121RowsLastName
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

def ExactCoordinate (d : MeasuredIteration V Z J) (f s i : V.obj) :=
  ∀ G (g : Generic (d.stages i).forcing G), OnRun V f i G →
    g.mem (g.name (V.app s i)) (g.name (d.stages i).carrier) ∧
      ∀ z, g.mem z (g.name (V.app s i)) ↔ CellTail d f i g z

theorem last_map [Countable V.obj] (run : IterationRun D₀ book f)
    (sub : V.sub I J) (sm : V.AtMost I V.omega)
    (pres : ∀ i, V.mem i I → RunDomain V f i) :
    ∃ s, Supported V J s ∧ NameBounds D₀ s ∧ (∀ i, Dom V.toSets s i ↔ V.mem i I) ∧
      ∀ i, V.mem i I → ExactCoordinate D₀ f s i := by
  obtain ⟨φ,code⟩ := last_answer_code
  obtain ⟨B,s,ms,ev⟩ := witness_function (A:=I) (lastNameD V φ)
    (push book.conditions (push book.edges (push book.carriers (push f (V.env V.empty))))) (by
      intro i mi
      have j := sub _ mi
      obtain ⟨n,cmp,h⟩ := last_name (book.table.code i j) (D₀.starts _ j) code f i
        (D₀.stages i).carrier
      exact ⟨n,_,_,_,_,(book.table.conditions i j _).mpr rfl,(book.table.edges i j _).mpr rfl,
        (book.table.carrier i j _).mpr rfl,rfl,cmp,h⟩)
  have got (i) (mi : V.mem i I) : let P := book.table.code i (sub _ mi)
      CompactName V P.carrier (D₀.stages i).carrier (V.app s i) ∧
        Answers V φ P.carrier P.edges V.empty (V.ordered f i) (V.app s i) (D₀.stages i).carrier := by
    obtain ⟨c,e,a,x,mc,me,ma,ex,h⟩ := ev _ mi
    rw [(book.table.conditions _ (sub _ mi) c).mp mc,(book.table.edges _ (sub _ mi) e).mp me,
      (book.table.carrier _ (sub _ mi) a).mp ma,ex] at h
    exact h
  have bd (i) (mi : V.mem i I) := stage_name_limits D₀ (sub _ mi)
    (book.table.code i (sub _ mi)) (got i mi).1
  refine ⟨s,⟨I,B,sub,sm,ms⟩,⟨?_,?_⟩,fun _ =>
    ⟨fun ⟨_,e⟩ => (pair_domain ms e).1,fun m => ⟨_,(ms.2 _ m).2⟩⟩,?_⟩
  · intro i x e
    rw [← map_at ms e]
    exact (bd _ (pair_domain ms e).1).1
  · intro j mj H X c e a b row i x ij m
    rw [← map_at ms m]
    exact (bd _ (pair_domain ms m).1).2 _ mj ij _ _ _ _ _ _ row
  intro i mi G g all
  have j := sub _ mi
  let P := book.table.code i j
  obtain ⟨q,mq,tail⟩ := run.exact_coordinate j (pres i mi) g all
  have act := (answers_iff P (D₀.starts i j) code).mp (got i mi).2 G g (D₀.generic_top j g)
  have e := (last_answer_iff P g).mp act _ mq
    (fun z => (tail z).trans (last_cell_iff run j (pres i mi) g z).symm)
  rw [e]
  exact ⟨mq,tail⟩

end
end IU11121.Spectra.FreshRows
