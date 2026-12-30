import B2OwnReplyLaw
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



theorem firstBook.returnStockAt
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (sym : lowerSymbol G c) (b₁ : lowerBendCode G q) (a₁ : bendArgs V Z₀ c)
    (test : fullSymbol G Z₂) (b₂ : bendSymbol G r) (a₂ : bendArgs V Z₁ Z₂)
    (u₀ : V.sub (V.app a₀.H δ) D) (tr : V.isTrans D) (ld : V.mem L D) :
    returnStock V D (readKit G) δ K L j c q r Z₀ Z₁ := by
  intro m _ κ kd N _ y _ a _ ea em f _ p _ ep act C _ lev m₀ m₁ hit θ td
  subst a p
  have eq := lev.agrees tr (fun _ t => u₀ _ (a₀.levelsOk.mono l.1.1.1 (at_top _ _) kd _ t))
    a₀.levelsOk l.1.1.1 kd
  subst C
  obtain ⟨_,_,_,_,κ',p,n,v,N',e,_⟩ := (h.book.upper _ _ _).mp act
  obtain ⟨rfl,g⟩ := ordered_inj (M:=V) (e.symm.trans em)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) g
  obtain ⟨ν,Y,t,k,u,t₁,t₂⟩ := h.largeReply l d₀ test b₂ a₂ kd m₁ e act hit td
  obtain ⟨χ,cd,z,dd,cell⟩ := h.lowerCell l u₀ tr t₁ t₂
  have split {x y} := @sharp_ambient_ordered_mem_fields V _ x y tr
  have sc := (split (tr _ ld _ t₁)).1
  have rr := (split sc).2
  exact ⟨_,u,t,k,_,(split rr).2,_,rr,rfl,_,sc,rfl,t₁,t₂,_,cd,_,dd,cell,
    h.useLower l.1 sym b₁ u₀ tr e act m₀ a₁ hit t₁ cd cell.1⟩


end IU13B2.Dyadic.InternalTree.Loom
