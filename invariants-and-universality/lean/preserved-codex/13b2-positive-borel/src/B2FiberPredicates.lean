import B2FiberColumns
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

include c₀ in
theorem fiberModel.atoms (v : codes V n T U')
    (i₀ : V.mem i n) (j₀ : V.mem j n)
    (e : atom V U Y i j True ∧ atom V U' Y' i j True ∨
      atom V U Y i j False ∧ atom V U' Y' i j False) :
    fiberHolds V n X T U I K f p Y Y' := by
  intro a D g t k l
  obtain ⟨g₁,m,b⟩ := l.2.2 _ i₀
  obtain ⟨g₂,r,c⟩ := l.2.2 _ j₀
  have w := (v _).mpr l.2.1
  rcases e with ⟨z,d⟩|⟨z,d⟩
  · have y := (c₀.eqHit k m.1 r.1).symm
    rw [b,c] at y
    rw [d]
    simp only [w, true_and,not_true_eq_false,false_and,or_false]
    refine Iff.trans (fiberHit.congr ?_) y
    intro x h
    rw [z,m.2 _ h,r.2 _ h]
    simp only [(l.1.2 _ h).1, true_and,not_true_eq_false,false_and,or_false]
  have y := (c₀.memHit k m.1 r.1).symm
  rw [b,c] at y
  rw [d]
  simp only [w,true_and,not_false_eq_true,false_and,false_or]
  refine Iff.trans (fiberHit.congr ?_) y
  intro x h
  rw [z,m.2 _ h,r.2 _ h]
  simp only [(l.1.2 _ h).1,true_and,not_false_eq_true,false_and,false_or]

include c₀ in
theorem fiberModel.neg (v : codes V n T U') (h : fiberHolds V n X T U I K f p Y Y')
    (l : minus V U Y L) (r : minus V U' Y' L') : fiberHolds V n X T U I K f p L L' := by
  intro a D g t i k
  rw [c₀.negative i k.1 l,h _ _ _ _ i k,r,and_iff_right ((v _).mpr k.2.1)]

include c₀ in
theorem fiberModel.conjunction (h : fiberHolds V n X T U I K f p Y Y')
    (q : fiberHolds V n X T U I K f p L L')
    (l : IU13B1.Large.meet V Y L R) (r : IU13B1.Large.meet V Y' L' R') : fiberHolds V n X T U I K f p R R' := by
  intro a D g t i k
  rw [c₀.meet i k.1 l,h _ _ _ _ i k,q _ _ _ _ i k,r]


end IU13B2.Dyadic.InternalTree.Loom
