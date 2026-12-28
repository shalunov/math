import RelayUniform
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull

def edgeCut (V : ZFCModel.{0}) (L Q R : V.obj) :=
  ∀ z, V.mem z R ↔ V.mem z L ∧ ∃ p q, V.mem p Q ∧ V.mem q Q ∧ z = V.ordered p q

theorem cut_edges (V : ZFCModel.{0}) (L Q : V.obj) : ∃ R, edgeCut V L Q R := by
  obtain ⟨R,h⟩ := V.cut L (V.env Q)
    (fun s => ∃ p q, V.mem p (s 1) ∧ V.mem q (s 1) ∧ s 0 = V.ordered p q) (by int16410)
  exact ⟨_,h⟩

theorem edgeCut.law (c : edgeCut V L Q R) (p q : V.obj) :
    V.atPair R p q ↔ V.mem p Q ∧ V.mem q Q ∧ V.atPair L p q := by
  constructor
  · intro w
    obtain ⟨u,x,y,a,b,l⟩ := (c _).mp w
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) l
    exact ⟨a,b,u⟩
  rintro ⟨a,b,u⟩
  exact (c _).mpr ⟨u,_,_,a,b,rfl⟩

def edgeCut.showOrder (c : edgeCut V L Q R) (o : OrderOn V Q L) :
    Presentation (internalOrder o) :=
  ⟨Q,R,fun _ => Iff.rfl,c.law⟩

def carriesCuts (V : ZFCModel.{0}) (P L A : V.obj) :=
  ∀ a Q, V.mem a A → Cut V P a Q → V.mem Q A ∧ ∃ R, V.mem R A ∧ edgeCut V L Q R

theorem carry_cuts (h : Universe V k χ H) (p : V.mem P H) (l : V.mem L H) :
    Enough V H (carriesCuts V P L) := by
  have q := find2 V H (fun p a _ z => Cut V p a z) P (by
    intro p a i z
    unfold Cut early support
    int16410)
  have r := find2 V H (fun l a _ z => edgeCut V l a z) L (by
    intro l a i z
    unfold edgeCut
    int16410)
  apply (q.both r).apply
  intro A _ w a Q b c
  obtain ⟨_,m,j⟩ := w.1 _ _ b b ⟨Q,h.subset p (fun _ z => ((c _).mp z).1),c⟩
  have u : V.mem Q A := (Rise.cut_unique j c) ▸ m
  obtain ⟨R,v⟩ := cut_edges V L Q
  exact ⟨u,w.2 _ _ u u ⟨R,h.subset l (fun _ z => ((v _).mp z).1),v⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
