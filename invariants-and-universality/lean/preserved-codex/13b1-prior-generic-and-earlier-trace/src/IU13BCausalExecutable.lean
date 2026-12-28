import IU13BCausalProgram

namespace IU13B1.Causal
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
variable {δ : Rule}
variable {o : V.obj}

theorem compute (h : Pack V a F o P W f j) :
    program V a B i v ↔ ReadSlot V F o P W f j B i v := by
  constructor
  · rintro ⟨_,_,_,_,_,_,q,t⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := unique h q
    exact t
  exact fun r => ⟨_,_,_,_,_,_,h,r⟩

theorem causal (V : ZFCModel.{0}) (a D K : V.obj) : Prior V program a D K := by
  intro i _ v _ X Y e
  refine exists_congr fun F => exists_congr fun o => exists_congr fun P =>
    exists_congr fun W => exists_congr fun f => exists_congr fun j => and_congr Iff.rfl ?_
  unfold ReadSlot
  exact and_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun _ =>
      and_congr (history_same e) Iff.rfl)))

def Chart (V : ZFCModel.{0}) (F o P W f j D K B : V.obj) :=
  ∃ a, Pack V a F o P W f j ∧ Solves V program a K D B

theorem chartF (F o P W f j D K B : Nat) :
    Uniform (fun V s => Chart V (s F) (s o) (s P) (s W) (s f) (s j) (s D) (s K) (s B)) := by
  unfold Chart
  apply exF
  apply con
  · apply packF
  apply solvesF expressed

theorem chart (d : V.Ordinal D) (F o P W f j K : V.obj) : ∃ B, Chart V F o P W f j D K B := by
  obtain ⟨a,h⟩ := pack V F o P W f j
  obtain ⟨B,b⟩ := recursion expressed (causal V a D K) d
  exact ⟨B,a,h,b⟩

theorem Chart.eqn (ch : Chart V F o P W f j D K B) (m : V.mem i D) (l : V.atPair K i v) :
    V.atPair B i v ↔ ReadSlot V F o P W f j B i v := by
  obtain ⟨a,h,b⟩ := ch
  exact (b.2 _ m _ l).trans (compute h)

end IU13B1.Causal
