import B2OwnUnpadVertical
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


theorem inspection.ticket_horizontal (r : inspection V κ H γ β B X Y K J U N Z F T π L A s t)
    (d : V.mem i κ) (e : V.mem j κ) (ij : V.mem i j)
    (l : relativeLast V (sharpMarkedDefBase V B) (shiftPoint V π L j) W) {C S : V.obj}
    (u : sharpEMTicketFrame V B W C E S) (q : V.mem c C)
    (w : V.mem n V.omega) (g : indexWord V κ i j n z) (g' : indexWord V κ i j n t₀)
    (am : V.Map a V.omega W) (bm : V.Map b V.omega W)
    (h : indexMix V π L i n z t₀ a b) :
    V.atPair S c a ↔ V.atPair S c b := by
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  obtain ⟨k,m,f,m₀,t⟩ := r.prefix G ((sharp_actual_em_internal_frame_codes G u) ▸ q)
  obtain ⟨x,y,xm,px,xg⟩ := r.pad e l am m₀
  obtain ⟨y',v,ym,py,yg⟩ := r.pad e l bm m₀
  have h' : indexMix V π L i n z t₀ x y' := by
    intro j j₀
    by_cases o : V.mem j m
    · rw [map_at xm ((xg _ _ o).mp (am.2 _ j₀).2),map_at ym ((yg _ _ o).mp (bm.2 _ j₀).2)]
      exact h _ j₀
    rw [px _ j₀ o,py _ j₀ o]
    exact .inl ⟨rfl,(r.ordinal d).1 _ (r.point d).2.1 _ V.laws.infinity.1.1⟩
  exact (t _ _ _ _ _ _ _ e l u am y xm xg).trans
    ((r.horizontal d e ij l f m₀ w y v xm ym px py g g' h').trans
      (t _ _ _ _ _ _ _ e l u bm v ym yg).symm)

end IU13B2.Dyadic.InternalTree.Loom
