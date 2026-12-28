import IU11121RowsBoundedNames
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
variable {O : Forcing.Order V.toSets} (P : Presentation O)

def stableSentence (φ : Formula) := Formula.imp (.imp φ .bot) .bot

theorem always_iff [Countable V.obj] (hp : O.valid p) (σ : ℕ → V.obj) (φ : Formula) :
    Interpret V P.edges σ (stableSentence φ) p ↔
      ∀ G (g : Generic O G), p ∈ G → φ.holds g.mem (g.name ∘ σ) := by
  rw [interpret_iff P _ _ hp]
  constructor
  · intro h G g m
    have t := (g.truth σ (stableSentence φ)).mpr ⟨p,m,h⟩
    exact Classical.byContradiction (show ¬¬ φ.holds g.mem (g.name ∘ σ) from t)
  · intro h q le bad
    obtain ⟨G,g,m⟩ := generate O le.1
    have neg := (g.truth σ (.imp φ .bot)).mpr ⟨q,m,bad⟩
    exact False.elim (neg (h G g (g.weaker _ m _ le)))

def stageAccept (V : ZFCModel.{0}) (e p a c : V.obj) :=
  Interpret V e (push a (V.env c)) (stableSentence (.mem 0 1)) p

def stageBelow (V : ZFCModel.{0}) (e p a b r : V.obj) :=
  Interpret V e (push a (push b (V.env r))) (stableSentence (Forcing.Syntax.entry 2 0 1)) p

theorem accepts_iff [Countable V.obj] (hp : O.valid p) :
    stageAccept V P.edges p a c ↔
      ∀ G (g : Generic O G), p ∈ G → g.mem (g.name a) (g.name c) :=
  always_iff P hp _ _

theorem below_iff [Countable V.obj] (hp : O.valid p) :
    stageBelow V P.edges p a b r ↔
      ∀ G (g : Generic O G), p ∈ G →
        HasEdge g.mem (g.name r) (g.name a) (g.name b) := by
  unfold stageBelow
  rw [always_iff P hp]
  refine forall_congr' fun G => forall_congr' fun g => forall_congr' fun _ => ?_
  exact (Forcing.Syntax.holds_entry (extension P g).toSets _ (extension P g).laws _ _ _).trans
    (edge_equiv (extension P g) _ _ _).symm

theorem dAccept (V : ZFCModel.{0}) (e p a c : ℕ) :
    V.D (fun s => stageAccept V (s e) (s p) (s a) (s c)) := by
  refine (dInterpret V (stableSentence (.mem 0 1)) e p (push a (fun _ => c))).congr ?_
  intro s
  have ee : (fun i => s (push a (fun _ => c) i)) = push (s a) (V.env (s c)) := by
    funext i
    cases i <;> rfl
  rw [ee]
  rfl

theorem dBelow (V : ZFCModel.{0}) (e p a b r : ℕ) :
    V.D (fun s => stageBelow V (s e) (s p) (s a) (s b) (s r)) := by
  refine (dInterpret V (stableSentence (Forcing.Syntax.entry 2 0 1)) e p
    (push a (push b (fun _ => r)))).congr ?_
  intro s
  have ee : (fun i => s (push a (push b (fun _ => r)) i)) =
      push (s a) (push (s b) (V.env (s r))) := by
    funext i
    rcases i with _ | (_|i) <;> rfl
  rw [ee]
  rfl

end
end IU11121.Spectra.FreshRows
