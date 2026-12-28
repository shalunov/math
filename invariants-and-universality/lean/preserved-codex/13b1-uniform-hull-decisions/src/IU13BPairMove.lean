import IU13BPairSuccessor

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

include it oJ sJ progress ret pa in
theorem move (da : V.mem D A)
    (start : Tile V P L A J i b F) (prepared : Prepared V P L A i b)
    (prod : V.Product P P B₁) :
    ∃ j q B, V.sub B B₁ ∧ Tile V P L A J j q B ∧ Prepared V P L A j q ∧
      MoveTo V P L J D i b F j q B ∧ ∃ R, Cut V P j R ∧ Tracks V R L j q F := by
  obtain ⟨ij,ia,Q,c,m,fr⟩ := start
  have selectTime : ∃ j, V.mem j J ∧ V.mem j A ∧ V.sub i j ∧ (V.mem D J → V.sub D j) := by
    by_cases h : V.mem D J
    · rcases oJ.2.2 _ _ ij h with e | l | r
      · exact ⟨D,h,da,e ▸ refl _,fun _ => refl _⟩
      · exact ⟨D,h,da,(ord_mem oJ h).1 _ l,fun _ => refl _⟩
      exact ⟨i,ij,ia,refl _,fun _ => (ord_mem oJ ij).1 _ r⟩
    exact ⟨i,ij,ia,refl _,fun r => (h r).elim⟩
  obtain ⟨j,jj,ja,l,k⟩ := selectTime
  obtain ⟨R,r⟩ := cut_exists V P j
  obtain ⟨q,qm,pre,tr,ok⟩ := progress _ _ ij ia jj ja l Q R c r b F m fr prepared
  have chooseD : ∃ X, DenseOn V P L X ∧ V.mem X A ∧ (DenseOn V P L D → D = X) := by
    by_cases h : DenseOn V P L D
    · exact ⟨D,h,da,fun _ => rfl⟩
    exact ⟨P,⟨refl _,fun _ y => ⟨_,y,it.orderOn.refl _ y⟩⟩,pa,fun r => (h r).elim⟩
  obtain ⟨X,d,y,v⟩ := chooseD
  let M := Cross.graph (cut_order it.orderOn r)
  have restr : Restricted V L R M.edges := fun _ _ => M.edge _ _
  obtain ⟨B,sub,g,k',li⟩ := fresh_front it (sJ _ ij) (sJ _ jj) l c r restr prod ret fr qm pre tr d ja y
  exact ⟨_,_,_,sub,⟨jj,ja,R,r,qm,g⟩,ok,⟨l,k,pre,k',fun h => (v h).symm ▸ li⟩,R,r,tr⟩

end IU13B1.PairedCuts
