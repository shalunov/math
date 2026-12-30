import B2OwnMenuFormula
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


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {M₁ M₂ J₁ J₂ T₁ T₂ k₁ k₂ x₁ y₁ z₁ z₂ X₁ X₂ o₀ o₁ o₂ : V.obj}

/-- The tag distinguishes the start, reply and final-bit turns.
    Histories are stored as actual graphs in the transitive carrier. -/
def boardPoint (V : ZFCModel.{0}) (a n x y M₁ J : V.obj) :=
  V.ordered a (V.ordered n (V.ordered x (V.ordered y (V.ordered M₁ J))))

theorem boardPoint.inj
    (h : boardPoint V a n x y M₁ J = boardPoint V b k x₁ y₁ M₂ J₂) :
    a = b ∧ n = k ∧ x = x₁ ∧ y = y₁ ∧ M₁ = M₂ ∧ J = J₂ := by
  obtain ⟨i,j⟩ := ordered_inj (M:=V) h
  obtain ⟨i',j'⟩ := ordered_inj j
  obtain ⟨k',r⟩ := ordered_inj j'
  obtain ⟨p,q⟩ := ordered_inj r
  exact ⟨i,i',k',p,ordered_inj q⟩

theorem boardPoint.parts (h : V.isTrans P) (v : V.mem (boardPoint V a n x y M₁ J) P) :
    V.mem a P ∧ V.mem n P ∧ V.mem x P ∧ V.mem y P ∧ V.mem M₁ P ∧ V.mem J P := by
  have split {u v} := @sharp_ambient_ordered_mem_fields V _ u v h
  obtain ⟨a₁,b⟩ := split (show V.mem (V.ordered a _) P from v)
  obtain ⟨n₁,b⟩ := split b
  obtain ⟨x',b⟩ := split b
  obtain ⟨y',b⟩ := split b
  exact ⟨a₁,n₁,x',y',split b⟩

theorem boardPoint.member (h : Fragment.Tuples V P)
    (v : V.mem a P) (s : V.mem n P) (t : V.mem x P) (u : V.mem y P)
    (w : V.mem M₁ P) (l : V.mem J P) :
    V.mem (boardPoint V a n x y M₁ J) P :=
  h _ _ v (h _ _ s (h _ _ t (h _ _ u (h _ _ w l))))

def recordAdd (V : ZFCModel.{0}) (M₁ n x : V.obj) :=
  V.adjoin M₁ (V.ordered n x)

theorem recordAdd.read :
    V.atPair (recordAdd V M₁ n x) i y ↔ V.atPair M₁ i y ∨ i = n ∧ y = x := by
  change V.mem (V.ordered i y) (V.adjoin M₁ (V.ordered n x)) ↔ _
  rw [V.adjoin_iff]
  exact or_congr Iff.rfl ⟨ordered_inj (M := V),by rintro ⟨rfl,rfl⟩; rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
