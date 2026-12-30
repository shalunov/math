import B2LocalEventInjective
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


variable {S₀ : returnData V} {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (q₀ : ownedQuotient V Z X j δ H A η k w T L p S₀)


variable {U' : V.obj}

def ownedTuple (V : ZFCModel.{0}) (n X T U p a D g t : V.obj) :=
  V.mem g X ∧ V.Map g D U ∧ V.Map t n T ∧ ∀ i, V.mem i n →
    ∃ h, V.mem h X ∧ fiberRow V X D g i h ∧ fiberValue V p h a = V.app t i

def ownedHolds (V : ZFCModel.{0}) (A : V.obj) (S : returnData V) (n X T U p Y Y' : V.obj) :=
  ∀ a D g t, ownedIndex V A S a D → ownedTuple V n X T U p a D g t →
    (fiberTruth V S.f a D g Y ↔ V.mem t Y')

include q₀ in
theorem ownedQuotient.atoms (v : codes V n T U')
    (i₀ : V.mem i n) (j₀ : V.mem i' n)
    (e : atom V U Y i i' True ∧ atom V U' Y' i i' True ∨
      atom V U Y i i' False ∧ atom V U' Y' i i' False) :
    ownedHolds V A S₀ n X T U p Y Y' := by
  intro a D g t k l
  obtain ⟨g₁,x₁,m,b⟩ := l.2.2.2 _ i₀
  obtain ⟨g₂,x₂,r,c⟩ := l.2.2.2 _ j₀
  have w := (v _).mpr l.2.2.1
  rcases e with ⟨z,d⟩|⟨z,d⟩
  · have y := (q₀.eqHit k x₁ x₂ m.1 r.1).symm
    rw [b,c] at y
    rw [d]
    simp only [w,true_and,not_true_eq_false,false_and,or_false]
    refine Iff.trans (fiberHit.congr ?_) y
    intro x h
    rw [z,m.2 _ h,r.2 _ h]
    simp only [(l.2.1.2 _ h).1,true_and,not_true_eq_false,false_and,or_false]
  have y := (q₀.memHit k x₁ x₂ m.1 r.1).symm
  rw [b,c] at y
  rw [d]
  simp only [w,true_and,not_false_eq_true,false_and,false_or]
  refine Iff.trans (fiberHit.congr ?_) y
  intro x h
  rw [z,m.2 _ h,r.2 _ h]
  simp only [(l.2.1.2 _ h).1,true_and,not_false_eq_true,false_and,false_or]

end IU13B2.Dyadic.InternalTree.Loom
