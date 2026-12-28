import IU13BCausalAdvance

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

theorem recursion (h : Express δ) (p : Prior V δ a D K) (o : V.Ordinal D) :
    ∃ B, Solves V δ a K D B := by
  obtain ⟨B,b⟩ := votes h V a D K
  have sub : V.sub B K := fun _ m => ((b _).mp m).1
  have g (a B i v : Nat) : V.D (fun s => δ V (s a) (s B) (s i) (s v)) := localD (h a B i v) V
  let good := fun i => ∀ v, V.atPair K i v → (V.atPair B i v ↔ δ V a B i v)
  obtain ⟨Z,z⟩ := V.cut D (push K (push B (V.env a)))
    (fun s => ¬∀ v, V.atPair (s 1) (s 0) v →
      (V.atPair (s 2) (s 0) v ↔ δ V (s 3) (s 2) (s 0) v))
    (by repeat first | apply ZFCModel.D.neg | apply g | apply ZFCModel.D.every | apply ZFCModel.D.iff
                     | apply ZFCModel.D.imp | apply ZFCModel.D.atPair)
  change ∀ i, V.mem i Z ↔ V.mem i D ∧ ¬good i at z
  refine ⟨B,sub,?_⟩
  intro j m
  by_contra no
  obtain ⟨i,hi,min⟩ := V.laws.foundation _ (nonempty_set ((z _).mpr ⟨m,no⟩))
  obtain ⟨iD,ng⟩ := (z _).mp hi
  have r : Solves V δ a K i B := ⟨sub,fun l ml =>
    Classical.byContradiction fun n => min _ ml ((z _).mpr ⟨o.1 _ iD _ ml,n⟩)⟩
  obtain ⟨X,s,e⟩ := advance h p o iD r
  have ii := (V.mem_succ i i).mpr (.inr rfl)
  exact ng fun v l => (agrees p o b s (Large.next_ordinal (ord_mem o iD)).1 iD ii v).trans
    ((s.2 _ ii v l).trans (p _ iD _ l _ _ e))

end IU13B1.Causal
