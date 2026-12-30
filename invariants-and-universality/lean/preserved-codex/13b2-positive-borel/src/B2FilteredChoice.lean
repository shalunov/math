import B2SecondFilter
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

theorem tagPolicy.filteredWidth
    (z : tagPolicy G a₀ d c X ξ τ W A₀ j K L xx rules PP II JJ)
    (filter₀ : secondFilter a₀.ext rules PP (a₀.emb.j (V.app a₀.H δ)) yy RR)
    (t : responseLedger a₀ d Q RR PP II JJ)
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d) (w : a₀.ext.mem nn a₀.ext.omega) :
    ∃ r μ Y, a₀.emb.j r = a₀.ext.app JJ nn ∧ r = V.ordered μ Y ∧
      a₀.ext.mem (a₀.emb.j μ) (a₀.ext.app (a₀.emb.j d) (a₀.ext.app a₀.F (a₀.ext.app II nn))) := by
  obtain ⟨m,r,ma,ra,e,g,q⟩ := t.old w
  obtain ⟨⟨κ,μ,y,Y,rfl,rfl,u⟩,_⟩ := (h.rule.2 _ _ ma ra).mp q
  have read : ∀ {η a}, a₀.ext.app a₀.F (a₀.ext.app II nn) = a₀.emb.j (V.ordered η a) →
      V.mem η δ → V.mem κ δ := by
    intro η a i k
    have f := (ordered_inj (a₀.emb.inj _ _ (e.trans i))).1
    exact f.symm ▸ k
  have km : V.mem κ δ := by
    have root (s : rootOffer G a₀ d c X τ W A₀ j K (a₀.ext.app a₀.F (a₀.ext.app II nn))) : V.mem κ δ := by
      obtain ⟨_,_,_,f,_,p⟩ := s
      exact read f p.upperWidth.1
    rcases internalTime w with rfl|⟨i,v,rfl⟩
    · exact root z.start
    have mass := (a₀.table.1.2 _ (t.run.indices.2 _ w).1).1
    obtain ⟨x,f,p⟩ := (t.run.least _ w).1
    rw [← map_at a₀.table.1 f] at p
    rcases ((z.later _ _ v mass).mp ((filter₀ _ _ w mass).mp p).1).2 with s|s
    · exact root s
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,f',_,c'⟩ := s
    exact read f' c'.upperWidth.1
  refine ⟨_,μ,Y,g,rfl,?_⟩
  rw [← e,lift_app a₀.emb d₀.1 ma,d₀.2 _ _ km ma,a₀.emb.mem]
  exact u


end IU13B2.Dyadic.InternalTree.Loom
