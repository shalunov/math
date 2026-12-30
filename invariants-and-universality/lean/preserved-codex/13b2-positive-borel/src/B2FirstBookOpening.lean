import B2FirstBookRetained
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

variable {C EL ER ML MR Fl Fr Bdy o : V.obj}

variable (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)

include h in
theorem firstBook.opening
    (l : Woodin V δ) (s₀ : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (w : wordAt a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy) a₀.ext.empty ww)
    (e₀ : a₀.ext.mem oo a₀.ext.omega) (o : V.Ordinal θ) (dt : V.mem δ θ) :
    ∃ e, a₀.ext.mem oo e ∧ highOpening G a₀ d c X τ W A₀ j i K L Q θ e := by
  have r := ((sectionLevels.read _ _ _ _).2 _ w.1 _).mp w.2.1
  obtain ⟨n,u,v,f,t⟩ := entryBack.make w.1 w.2.2 r
  have hn := a₀.emb.inj _ _ (t.2.2.2.2.1.trans a₀.emb.zero.symm)
  have hf := a₀.emb.inj _ _ (t.2.2.2.2.2.1.trans ((rootWord.empty w).trans a₀.emb.zero.symm))
  subst n f
  have hu := noPrefixOfZero t.2.2.1
  have hv := noPrefixOfZero t.2.2.2.1
  subst u v
  obtain ⟨e,m,κ,N,Z₁,μ,Y,Z,late,_,⟨hit,tag,eq,up,rc,k,row,acc⟩,_⟩ :=
    h.letter l s₀ d₀ t V.laws.infinity.1.1 e₀ l.1.2.1 o dt
  refine ⟨e,late,m,κ,N,Z,Z₁,μ,Y,hit,eq,tag,?_,k,row,acc⟩
  unfold moveTag at tag
  subst m
  exact ⟨κ,N,V.empty,rfl,up,rc⟩


end IU13B2.Dyadic.InternalTree.Loom
