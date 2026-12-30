import B2OwnPlayPass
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


def boardZero (V : ZFCModel.{0}) :=
  boardAdvance V V.empty V.empty (V.succ V.empty) (V.succ (V.succ V.empty))

def boardOne (V : ZFCModel.{0}) :=
  boardAdvance V (V.succ V.empty) V.empty (V.succ V.empty) (V.succ (V.succ V.empty))

def boardNext (V : ZFCModel.{0}) (n x y M₁ J m r : V.obj) :=
  boardPoint V V.empty (V.succ n) x y (recordAdd V M₁ n m) (recordAdd V J n r)

theorem boardTable.dual
    (h : letterBoard V δ P S₁ S₂ d Q T E)
    (l : closedPlan V P T E (boardStart V) G₁ A f)
    (z : boardTable V δ P S₁ S₂ d G₁ Y R)
    (s : boardCore V P G₁ n x y M₁ J) (u : V.mem m P)
    (t : V.atPair R (boardPoint V V.empty n x y M₁ J) m) :
    ∃ r x₁, V.mem r P ∧ V.atPair Q m r ∧ inkStep V n x x₁ ∧
      V.mem (boardNext V n x₁ y M₁ J m r) Y ∧
      V.mem (boardNext V n x₁ (V.adjoin y n) M₁ J m r) Y ∧
      boardZero V f (boardPoint V V.empty n x y M₁ J) m (boardNext V n x₁ y M₁ J m r) ∧
      boardOne V f (boardPoint V V.empty n x y M₁ J) m (boardNext V n x₁ (V.adjoin y n) M₁ J m r) := by
  have c := (z.moves _ _ _ _ _ s _ u).mp t
  obtain ⟨r,x₁,v,q,i,k,b⟩ := h.closedStep l s u c
  have e := (l.policy.2 _ (h.closedIssue l s u c)).2
  rw [k] at e
  obtain ⟨i₀,i₁⟩ := inkStep.moves s.second
  have d₀ := b _ i₀
  have d₁ := b _ i₁
  have ne : V.succ V.empty ≠ V.empty := by
    intro eq
    have j := at_top V V.empty
    rw [eq] at j
    exact V.laws.empty_spec _ j
  exact ⟨r,x₁,v,q,i,(z.entries _).mpr ⟨_,_,_,_,_,rfl,d₀⟩,
    (z.entries _).mpr ⟨_,_,_,_,_,rfl,d₁⟩,
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,e,rfl,rfl,.inl ⟨rfl,rfl⟩,rfl⟩,
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,e,rfl,rfl,.inr ⟨ne,fun _ => V.adjoin_iff _ _ _⟩,rfl⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
