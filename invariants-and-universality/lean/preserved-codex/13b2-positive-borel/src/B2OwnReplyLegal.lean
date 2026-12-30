import B2OwnReplyDecode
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



theorem lowerSymbol.legal (cs : lowerSymbol G c)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Inaccessible V δ) (u₀ : V.sub (V.app a₀.H δ) D) (tr : V.isTrans D)
    (small : V.mem m (V.app a₀.H δ)) (a : m = V.ordered κ (V.ordered y N))
    (kd : V.mem κ δ) (nk : V.mem χ κ) (cell : carriedCell V D (readKit G) ν Y χ z)
    (hit : V.atPair N c z)
    (r : ∀ c z, V.atPair Y c z → V.mem c G.C ∧ V.Map z V.omega (V.app a₀.H ν)) :
    V.atPair Q m (V.ordered ν Y) := by
  have s := a₀.levelsOk
  have cd := l.1.1.1 _ kd _ nk
  obtain ⟨nc,low,zm,E,par,w⟩ := cell.read l s cd u₀ tr
  have nd := l.1.1.1 _ cd _ nc
  have sm := rank_limit_closed_ordered s l.1.1 (inaccessible_no_last_rank l)
    (s.ordinals l.1.1 (at_top _ _) _ nd) (s.mono l.1.1 (at_top _ _) cd _ low)
  refine (h.book.rule.2 _ _ small sm).mpr ⟨⟨_,_,_,_,a,rfl,(ord_mem l.1.1 kd).1 _ nk _ nc⟩,?_⟩
  rintro f _ _ α _ rfl rfl _ act _
  obtain ⟨_,_,_,_,κ',p,n,v,N',e,_⟩ := (h.book.upper _ _ _).mp act
  obtain ⟨rfl,g⟩ := ordered_inj (M:=V) (e.symm.trans a)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) g
  obtain ⟨β,t,o⟩ := cs.decode h l e act ((ord_mem l.1.1 kd).1 _ nk _ nc) par
    (fixedMapUp (s.mono l.1.1 (below_top kd) nk) zm) w r hit sm
  exact ⟨_,_,_,t,rfl,rfl,o⟩


end IU13B2.Dyadic.InternalTree.Loom
