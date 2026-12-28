import ShuttleTruthEquation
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

variable {K₀ J₀ : V.obj} {t' Y' : E.obj}
variable (b' : NetworkPins V U A f i Z X R K₀ J₀)

theorem NetworkPins.cell_test (a : NetworkPins V U A f i Z X R K₀ J₀)
    (u : V.mem x U) (h : V.mem j A) (r : ∀ t, V.atPair f x t ↔ t = description V A L K i)
    (P : V.obj → Prop) :
    (¬∃ q, V.mem q X ∧ V.atPair R (mask V x j) q ∧ P q) ↔
      (¬∃ n, V.mem n V.omega ∧ V.atPair K j n ∧ P (port V n)) ∧
      ¬ ∃ k, V.mem k A ∧ V.atPair L j k ∧ P (mask V x k) := by
  constructor
  · intro d
    constructor
    · rintro ⟨n,b,l,v⟩
      exact d ⟨_,a.all.input b,(a.links u h r (a.all.input b)).mpr (.inl ⟨n,b,l,rfl⟩),v⟩
    rintro ⟨n,b,l,v⟩
    exact d ⟨_,a.all.cell u b,(a.links u h r (a.all.cell u b)).mpr (.inr ⟨n,b,l,rfl⟩),v⟩
  rintro ⟨w,z⟩ ⟨q,b,l,v⟩
  rcases (a.links u h r b).mp l with ⟨_,d,k,rfl⟩|⟨_,d,k,rfl⟩
  · exact w ⟨_,d,k,v⟩
  exact z ⟨_,d,k,v⟩

theorem all_links (a : NetworkPins V U A f i Z X R K₀ J₀) (m : V.Map f D Y)
    (e : Inclusion V E) (l : E.mem t' (C E)) (v : V.mem p X) :
    inBand e A f i t' p ↔ ¬∃ q, V.mem q X ∧ V.atPair R p q ∧ inBand e A f i t' q := by
  rcases (a.all _).mp v with ⟨n,b,rfl⟩|⟨n,b,rfl⟩|⟨x,j,u,h,rfl⟩
  · rw [in_port]
    constructor
    · rintro z ⟨q,w,k,c⟩
      obtain rfl := (a.bit b w).mp k
      exact (in_flip _ _ _ _ _ _).mp c z
    intro z
    exact Classical.byContradiction fun w => z ⟨_,a.all.flip b,(a.bit b (a.all.flip b)).mpr rfl,
      (in_flip _ _ _ _ _ _).mpr w⟩
  · rw [in_flip]
    constructor
    · rintro z ⟨q,w,k,c⟩
      obtain rfl := (a.dual b w).mp k
      exact z ((in_port _ _ _ _ _ _).mp c)
    exact fun z w => z ⟨_,a.all.input b,(a.dual b (a.all.input b)).mpr rfl,(in_port _ _ _ _ _ _).mpr w⟩
  obtain ⟨L,K,R',g,o,r⟩ := a.band.row _ u
  rw [in_cell e t' j m r,inherited_logic e o h K l,a.cell_test u h r (inBand e A f i t')]
  simp only [in_port,in_cell e t' _ m r]

end IU13B2.Dyadic.InternalTree.Loom
