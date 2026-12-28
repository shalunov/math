import IU13BHDecFront

namespace IU13B1.HullDecisions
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

open IU13B1.PairedCuts
variable {B₁ D₀ g₁ h : V.obj}

variable (it : Iteration V P L T D₀)
    (oJ : V.Ordinal J) (sJ : V.sub J V.omegaTwo)
    (progress : Advances V P L A J) (ret : Retrieval V P L A)
    (pa : V.mem P A) (nw : V.Map w V.omega A)
    (cl : Reading.ClosedPrefixes V A) (ont : V.Onto w V.omega A)

include it oJ sJ progress ret pa nw cl ont in
theorem refine_move (da : V.mem D A) (start : Tile V P L A J i b F)
    (prepared : Prepared V P L A i b) (s : Distinguishes V P L A i F)
    (prod : V.Product P P B₁) :
    ∃ j q B, V.sub B B₁ ∧ Tile V P L A J j q B ∧ Prepared V P L A j q ∧
      Distinguishes V P L A j B ∧ MoveTo V P L J D i b F j q B ∧
      ∃ R, Cut V P j R ∧ Tracks V R L j q F := by
  obtain ⟨j,q,_,_,⟨jj,ja,R,r,m,_⟩,p,⟨l,k,u,_⟩,R',r',tr⟩ :=
    PairedCuts.move it oJ sJ progress ret pa da start prepared prod
  have eq := V.laws.ext R' R (fun x => (r' x).trans (r x).symm)
  subst R'
  obtain ⟨ij,_,Q,c,_,fr⟩ := start
  have choose : ∃ X, DenseOn V P L X ∧ V.mem X A ∧ (DenseOn V P L D → D = X) := by
    by_cases h : DenseOn V P L D
    · exact ⟨D,h,da,fun _ => rfl⟩
    exact ⟨P,⟨refl _,fun _ y => ⟨_,y,it.orderOn.refl _ y⟩⟩,pa,fun r => (h r).elim⟩
  obtain ⟨X,d,y,v⟩ := choose
  obtain ⟨B,sub,g,k',li,h⟩ :=
    next_front it r (sJ _ ij) (sJ _ jj) l c cl nw ont ja d prod ret fr s m u tr y
  exact ⟨_,_,_,sub,⟨jj,ja,R,r,m,g⟩,p,h,⟨l,k,u,k',fun e => (v e).symm ▸ li⟩,R,r,tr⟩

theorem index (V : ZFCModel.{0}) (P L A J B : V.obj) :
    ∃ S, ∀ x, V.mem x S ↔ ∃ n i b F, Entry V P L A J B x n i b F ∧ Distinguishes V P L A i F := by
  obtain ⟨S,r⟩ := PairedCuts.records V P L A J B
  obtain ⟨S',d⟩ := V.cut S (push P (push L (V.env A)))
    (fun s => ∃ n i b F, Rise.Record V (s 0) n i b F ∧ Distinguishes V (s 1) (s 2) (s 3) i F) (by
      unfold Rise.Record
      repeat first | apply dDistinguishes | apply ZFCModel.D.some | apply ZFCModel.D.both | apply ZFCModel.D.orderedEq)
  refine ⟨S',?_⟩
  intro x
  rw [d,r]
  constructor
  · rintro ⟨⟨n,i,b,F,k⟩,_,_,_,_,j,u⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := record_uniq j k.1
    exact ⟨_,_,_,_,k,u⟩
  rintro ⟨n,i,b,F,k,u⟩
  exact ⟨⟨n,i,b,F,k⟩,n,i,b,F,k.1,u⟩

end IU13B1.HullDecisions
