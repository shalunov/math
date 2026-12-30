import B2OwnWordDigit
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


theorem digitWord.positive (p : digitWord V κ γ n z) 
    (nw : V.mem n V.omega) (h : indexTape V κ V.empty x n z H)
    (s : V.mem t₀ n) : V.mem γ (V.app H (V.succ t₀)) := by
  obtain ⟨_,r⟩ := h.step nw p.1.1 s
  exact r.2.1.1 _ (p.2 _ _ (p.1.1.2 _ s).2).1

theorem digitWord.peel (p : digitWord V κ γ n z) (q : digitWord V κ γ m Z)
    (d : V.mem x γ) (e : V.mem y γ) (o : V.Ordinal κ)
    (nw : V.mem n V.omega) (mw : V.mem m V.omega)
    (h : indexTape V κ V.empty x n z H) (g : indexTape V κ V.empty y m Z F)
    (s : V.mem i n) (t : V.mem j m) (w : V.app H (V.succ i) = V.app F (V.succ j)) :
    V.app z i = V.app Z j ∧ V.app H i = V.app F j := by
  obtain ⟨_,a⟩ := h.step nw p.1.1 s
  obtain ⟨_,b⟩ := g.step mw q.1.1 t
  rw [w] at a
  have l := p.1.1.2 _ s
  have r := q.1.1.2 _ t
  have u := p.before d o nw h i (V.omega_ord.1 _ nw _ s) s
  have v := q.before e o mw g j (V.omega_ord.1 _ mw _ t) t
  have eq : V.app z i = V.app Z j := by
    rcases o.2.2 _ _ l.1 r.1 with c|c|c
    · exact c
    · exact ((q.2 _ _ r.2).2.disjoint (ord_mem o r.1) c (o.2.1 _ r.1 _ c _ u) a b).elim
    exact ((p.2 _ _ l.2).2.disjoint (ord_mem o l.1) c (o.2.1 _ l.1 _ c _ v) b a).elim
  rw [eq] at a
  refine ⟨eq,?_⟩
  have c := o.1 _ l.1 _ u
  have f := o.1 _ r.1 _ v
  rcases o.2.2 _ _ c f with k|k|k
  · exact k
  · exact (not_self (a.lt b (ord_mem o f) k)).elim
  exact (not_self (b.lt a (ord_mem o c) k)).elim

end IU13B2.Dyadic.InternalTree.Loom
