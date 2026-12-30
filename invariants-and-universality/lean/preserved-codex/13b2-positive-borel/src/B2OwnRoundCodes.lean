import B2OwnRoundRoom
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



structure roundCodes (G : SharpEMDecoder V) (J κ c Z₂ q Z₀ G₁ W₁ Z₁ : V.obj) : Prop where
  large : Inaccessible V κ
  entry : entrySymbol G c
  lower : lowerSymbol G Z₂
  returnTest : lowerBendCode G q
  lowerArgs : bendArgs V Z₀ Z₂
  lowerSmall : V.mem Z₀ (V.app J κ)
  lowerMap : V.Map Z₀ V.omega (V.app J κ)
  upper : fullSymbol G G₁
  forwardTest : bendSymbol G W₁
  upperArgs : bendArgs V Z₁ G₁
  upperSmall : V.mem Z₁ (V.app J κ)
  upperMap : V.Map Z₁ V.omega (V.app J κ)

theorem roundCodes.make (a : actualAlphabet V δ) (l : Woodin V δ)
    (h : Inaccessible V κ) (kd : V.mem κ δ) (e : entrySymbol G c) :
    ∃ Z₂ q Z₀ G₁ W₁ Z₁, roundCodes G a.H κ c Z₂ q Z₀ G₁ W₁ Z₁ := by
  obtain ⟨x,s⟩ := lowerSymbol.existsCode G
  obtain ⟨y,f⟩ := fullSymbol.existsCode G
  obtain ⟨g,b⟩ := lowerBendCode.existsCode G
  obtain ⟨k,j⟩ := bendSymbol.existsCode G
  obtain ⟨H,v⟩ := a.levelsOk.restrict l.1.1.1 kd
  have r : rowLimit V κ H := ⟨h.1.1,v,h.2.1,fun _ => inaccessible_succ_mem h⟩
  have sub := v.trans h.1.1 (at_top _ _) _ (r.codes G)
  obtain ⟨u,m₀,e₀,z₀⟩ := bendArgs.small h v (sub _ s.1)
  obtain ⟨w,m₁,e₁,z₁⟩ := bendArgs.small h v (sub _ f.1)
  have eq := a.levelsOk.agree v l.1.1.1 (below_top kd) (at_top _ _)
  rw [←eq] at m₀ e₀ m₁ e₁
  exact ⟨x,g,u,y,k,w,h,e,s,b,z₀,e₀,m₀,f,j,z₁,e₁,m₁⟩

end IU13B2.Dyadic.InternalTree.Loom
