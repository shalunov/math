import IU13BPairFuse

namespace IU13B1.PairedCuts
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

open IU13B1.Prior

open IU13B1.Gap

variable {B₁ D₀ g₁ h : V.obj}
variable (it : Iteration V P L T D₀)
    (oJ : V.Ordinal J) (sJ : V.sub J V.omegaTwo)
    (progress : Advances V P L A J) (ret : Retrieval V P L A)
    (pa : V.mem P A) (nw : V.Map w V.omega A)

variable (sys : System V P L T D φ ψ) (rd : Rise.Ready V P L A)


include sys rd progress in
theorem climb_to (hj : V.mem J V.omegaTwo) (ja : V.mem J A)
    (hi : V.mem i V.omegaTwo) (ia : V.mem i A) (sub : V.sub i J) :
    Advance V P L A i J := by
  have w := V.laws.omegaTwo_spec.1.1
  have o := ord_mem w hj
  have s' := w.1 _ hj
  rcases w.2.2 _ _ hi hj with rfl|ij|ji
  · exact self sys.iter o
  · rcases split_ord o s' with l|⟨k,u,rfl⟩
    · exact fuse progress sys rd hj l ij ia
    obtain ⟨_,_,_,_,prev,h,all,_⟩ := rd
    have k₀ := s' _ u
    have k₁ := prev _ k₀ ja
    have ik : V.sub i k := ((V.mem_succ _ _).mp ij).elim
      (w.2.1 _ k₀ _) (fun g => g ▸ refl _)
    exact successor sys hi k₀ ik (progress i k ij ia u k₁ ik)
      (unit_interval sys k₀ h ja (all k k₁ k₀))
  exact (not_self (sub _ ji)).elim

def Obstruction (V : ZFCModel.{0}) (P L A H j : V.obj) :=
  V.mem j A ∧ ∃ i, V.mem i H ∧ V.mem i A ∧ V.sub i j ∧ ¬Advance V P L A i j

include sys rd in
theorem all_cuts : Advances V P L A V.omegaTwo := by
  obtain ⟨B,p⟩ := V.cut V.omegaTwo (push P (push L (push A (V.env V.omegaTwo))))
    (fun s => Obstruction V (s 1) (s 2) (s 3) (s 4) (s 0)) (by
      unfold Obstruction
      repeat first | apply dAdvance | apply ZFCModel.D.sub | apply ZFCModel.D.atom | apply ZFCModel.D.both | apply ZFCModel.D.some | apply ZFCModel.D.neg)
  change ∀ j, V.mem j B ↔ V.mem j V.omegaTwo ∧ Obstruction V P L A V.omegaTwo j at p
  intro i j hi ia hj ja h
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,y,min⟩ := V.laws.foundation _ (nonempty_set ((p _).mpr ⟨hj,ja,i,hi,ia,h,bad⟩))
  obtain ⟨x₀,x₁,z,v,z₁,l,n⟩ := (p _).mp y
  have r := V.laws.omegaTwo_spec.1.1.1 _ x₀
  have span : Advances V P L A x := by
    intro m k a b c d u
    exact Classical.byContradiction fun e => min _ c ((p _).mpr ⟨r _ c,d,_,r _ a,b,u,e⟩)
  exact n (climb_to span sys rd x₀ x₁ v z₁ l)

end IU13B1.PairedCuts
