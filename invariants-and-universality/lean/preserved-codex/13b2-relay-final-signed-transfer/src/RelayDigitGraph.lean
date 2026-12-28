import RelayNamedReal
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
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

def codeDigit (V : ZFCModel.{0}) (A L X K τ i t : V.obj) :=
  ∃ a p, V.mem a A ∧ V.atPair X i a ∧ V.atPair K p t ∧ Seek V L p a τ

theorem digits_ground (V : ZFCModel.{0}) (A L X K τ Y : V.obj) :
    ∃ Z, V.Rel V.omega Y Z (codeDigit V A L X K τ) := by
  obtain ⟨Z,h⟩ := V.relate V.omega Y (push A (push L (push X (push K (V.env τ)))))
    (fun s => codeDigit V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1))
    (by unfold codeDigit
        repeat first | apply dSeek | apply D.some | apply D.both | apply D.atom | apply D.atPair)
  exact ⟨Z,h⟩

theorem NameSlice.digits_read
    (h : NameSlice M H A U f forms (projectedHit V K I))
    (v : Visible e G₀ (ownFilter V A f (projectedHit V K I))) (d : V.Product U U D)
    (k : keepsChecks V H A) (m : V.mem M.carrier A) (t : V.mem τ A)
    (r : V.Rel A A X (Checked V M.carrier)) (z : V.Rel V.omega Y Z (codeDigit V A M.edges X K τ))
    (b : boundedRows V A Y K) (n : V.mem i V.omega) :
    i ∈ projectedHit V Z I ↔ E.mem (e.j i) (localValue e G₀ f τ) := by
  have i₀ := h.c.hull.digits _ n
  have val {a} (u : V.mem a A) (j : V.atPair X i a) : localValue e G₀ f a = e.j i := by
    rw [h.checked v k m i₀ u ((r.2 _ _ i₀ u).mp j),collapsed,h.c.digit n]
  constructor
  · rintro ⟨l,m₀,y⟩
    obtain ⟨_,_,_,l₀,eq⟩ := z.1 _ y
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    obtain ⟨_,_,a₀,j,b₀,s⟩ := (z.2 _ _ n l₀).mp y
    rw [← val a₀ j]
    exact ((h.model v d).member _ _ a₀ t).mp ⟨_,⟨_,m₀,b₀⟩,s⟩
  intro l
  obtain ⟨a,a₀,a₁⟩ := (k _ m).1 _ i₀
  have j := (r.2 _ _ i₀ a₀).mpr a₁
  rw [← val a₀ j] at l
  obtain ⟨_,⟨_,u,y⟩,s⟩ := ((h.model v d).member _ _ a₀ t).mpr l
  exact ⟨_,u,(z.2 _ _ n (b.pair y).2).mpr ⟨_,_,a₀,j,y,s⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
