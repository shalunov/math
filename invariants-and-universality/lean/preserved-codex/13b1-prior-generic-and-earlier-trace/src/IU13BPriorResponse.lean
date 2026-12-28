import IU13BPriorFailure

namespace IU13B1.Prior
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {h : V.obj} {env : Env V}
variable {α : Property}

open IU13B1.Bound
variable {yes : Bool}

def ValidCode (V : ZFCModel.{0}) (h t k r : V.obj) :=
  SyntaxTree.Point V V.omega h k t r ∧
  ∃ W, SyntaxTree.Represents V V.omega (V.power V.omega) h t k t r W

theorem reply_iff (yes : Bool) (m : real V x) :
    Reply V yes V.omega h t k r x ↔ (ValidCode V h t k r →
      sign yes (SyntaxTree.Evaluates V V.omega (V.power V.omega) h t k t r x)) := by
  constructor
  · rintro q ⟨pt,W,R,i,a,⟨n,b,z,w⟩,_,_⟩
    rcases q with j|⟨S,y,f⟩|ans
    · exact (j ⟨fun _ hi _ hj => pt _ _ hi hj,_,n,b⟩).elim
    · have a' : IU13B1.Bound.Tree V V.omega h t r R := fun j p l s => z j l p s
      exact ((broken.mp f) (SyntaxTree.rise (Sparse.unit V) w (a'.matching y))).elim
    exact (answers_iff yes m).mp ans
  intro z
  by_cases l : Marked V V.omega h k t r
  · obtain ⟨R,_,u⟩ := Candidate.decode V h t r
    by_cases w : Candidate.Founded V R
    · obtain ⟨d,i,n,j⟩ := l
      obtain ⟨a,q⟩ := Candidate.total w n
      obtain ⟨W,s⟩ := SyntaxTree.total V.omega (V.power V.omega) a
      exact .inr (.inr ((answers_iff yes m).mpr (z ⟨fun i k hi hk => d i hi k hk,
        W,R,i,a,⟨n,j,u,w⟩,q,s⟩)))
    exact .inr (.inl ⟨R,fun i n j m => u i j n m,broken.mpr w⟩)
  exact .inl l

end IU13B1.Prior
