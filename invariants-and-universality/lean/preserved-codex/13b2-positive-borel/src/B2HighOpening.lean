import B2HighRetained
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

theorem descentBook.noEmptyRival (h : descentBook G a₀ X ξ τ W A j B K L Q)
    (tag : moveTag V m κ p V.empty v N)
    (oj : V.Ordinal j) (l : V.mem (plusThree V β) j) :
    ¬rivalOccurrence V ξ j K L V.empty m V.empty κ β := by
  rintro ⟨ν,r,w,α,_,mw,e,_,kw,_,bad,_⟩
  have eq := V.map_ext mw (blankWord V ξ) (fun x u => (V.laws.empty_spec _ u).elim)
  subst w
  obtain ⟨_,_,_,_,κ',p',n',v',N',tag',_,_,y⟩ := (h.upper _ _ _).mp kw
  have z := (tag.inj (μ := κ') (q := p') (i := n') (u := v') (T := N') tag').2.2.1
  rw [y z.symm] at bad
  exact bad _ e (oj.1 _ l _ (at_top _ _))

def highOpening (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X τ W A j i K L Q θ : V.obj) (e : a.ext.obj) :=
  ∃ m κ N Z β μ N', recordHit a d
    (V.ordered V.empty (V.ordered V.empty V.empty)) κ N e ∧
    a.ext.app a.F e = a.emb.j m ∧ moveTag V m κ V.empty V.empty V.empty N ∧
    rootOffer G a d c X τ W A j K (a.emb.j m) ∧
    V.mem κ μ ∧ highRow G a d X V.empty τ W A j i L β μ N' ∧
    acceptedShift a Q m κ μ N' Z θ

theorem descentBook.highOpeningAt
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (p₀ : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b)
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
  obtain ⟨e,m,late,_,⟨κ,N,mt,_,rc⟩,_,κ',N',Z,β,μ,Y,hit,tag,eq,up,_,k,row,split⟩ :=
    h.highLetterAt p₀ l s₀ d₀ t V.laws.infinity.1.1 e₀ l.1.2.1 o dt
  obtain ⟨rfl,_,_,_,rfl⟩ := mt.inj tag
  refine ⟨e,late,m,κ,N,Z,β,μ,Y,hit,eq,mt,?_,k,row,split.resolve_right
    (h.noEmptyRival tag p₀.clock.1 row.tall)⟩
  unfold moveTag at mt
  subst m
  exact ⟨κ,N,V.empty,rfl,up,rc⟩

end IU13B2.Dyadic.InternalTree.Loom
