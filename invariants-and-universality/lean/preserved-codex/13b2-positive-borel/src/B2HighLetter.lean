import B2VisibleWidth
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

def highLetter (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X ξ τ W A j i K L Q θ f n p v m : V.obj) (e : a.ext.obj) :=
  ∃ u κ N Z β μ N', recordHit a d (V.ordered p (V.ordered n v)) κ N e ∧
    moveTag V m κ p n v N ∧ a.ext.app a.F e = a.emb.j m ∧
    V.atPair K (V.ordered f m) j ∧ freshRecord G a d c X τ W A f n u v j κ N ∧
    V.mem κ μ ∧ highRow G a d X f τ W A j i L β μ N' ∧
    (acceptedShift a Q m κ μ N' Z θ ∨ rivalOccurrence V ξ j K L f m n κ β)

theorem descentBook.highLetterAt
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (p₀ : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b)
    (l : Woodin V δ) (s₀ : entrySymbol G c) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (t : entryBack a₀.emb ξ X xx yy ii ww n u v f)
    (pn : V.mem p V.omega) (e₀ : a₀.ext.mem oo a₀.ext.omega) (x : V.mem ν δ)
    (o : V.Ordinal θ) (dt : V.mem δ θ) :
    ∃ e m, a₀.ext.mem oo e ∧
      a₀.ext.mem (a₀.emb.j ν) (a₀.ext.app (a₀.emb.j d) (a₀.ext.app a₀.F e)) ∧
      (∃ κ N, moveTag V m κ p n v N ∧ V.mem ν κ ∧
        freshRecord G a₀ d c X τ W A₀ f n u v j κ N) ∧
      highLetter G a₀ d c X ξ τ W A₀ j i K L Q θ f n p v m e := by
  obtain ⟨β,P,bank,_,above⟩ := h.highRows p₀ l d₀ t.1 t.2.1
  obtain ⟨a,u₁,lt⟩ := lengthRead.visible d₀ e₀ x l.1
  obtain ⟨e,κ,N,Z,y,s,rec₀,ps⟩ := t.prepared l s₀ d₀ (p₀.onWord t.1 t.2.1)
    p₀.clock.1 p₀.clock.2 pn u₁ bank.1
  obtain ⟨v₀,k₀⟩ := lt _ _ s.1 y s.2.2.2
  obtain ⟨μ,N',k,row⟩ := above _ rec₀.upperWidth.1
  have up := h.admit (at_top _ _) p₀.clock.2 (fun _ => rfl) t.1 t.2.1 s rec₀
  have r := h.shiftOrRival p₀.clock.1 ps (p := p) (n := n) (v := v) rfl up bank k row o dt
  exact ⟨e,_,v₀,by rw [s.2.2.1,a₀.emb.mem]; exact k₀,⟨κ,N,rfl,k₀,rec₀⟩,
    u,κ,N,Z,β,μ,N',s,rfl,s.2.1,up,rec₀,k,row,r⟩

end IU13B2.Dyadic.InternalTree.Loom
