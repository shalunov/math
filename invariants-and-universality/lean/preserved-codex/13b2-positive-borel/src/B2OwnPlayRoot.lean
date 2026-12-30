import B2OwnPlayLift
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


/-- The only use of a checked Silver word needed to defeat a rejected
    root. The mark is the actual bounded code for the decision data. -/
theorem rejectedRoot.fromCode (z : rejectedRoot V x)
    (h : Marked V α X R β f B T u x)
    (w : sharpEMCheck V B y) : False :=
  z B ⟨α,X,R,β,f,T,u,h⟩ y w

theorem comparisonPacket.code_needed [Countable V.obj]
    (c : comparisonPacket M R γ T U d e K L B β X Z 𝓙)
    (t : allLiteralTails V) (s : secondChallenge M γ T U d e K L B X 𝓙 S) :
    ∃ A γ J, V.Ordinal γ ∧ V.sub A γ ∧
      forcingTail V (sharpLiteralConstructible V A) J (fun y => y = A) γ ∧
      ∀ w, ¬sharpEMCheck V A w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,root⟩ := c.refuses_root s
  obtain ⟨Z₀,h⟩ := V.cartesian V.omega V.omega
  obtain ⟨W,k⟩ := V.cartesian V.omega Z₀
  have z := root _ _ h k
  obtain ⟨_,_,_,_,_,_,_,_,_,v,_,b⟩ := t.everySet _
  exact ⟨_,_,_,v.addresses.ord,v.bounded,b,fun _ => z.fromCode v⟩

end IU13B2.Dyadic.InternalTree.Loom
