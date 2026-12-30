import B2ShortAgreement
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

def shortTable (G : SharpEMDecoder V) (B γ J X Q : V.obj) :=
  ∃ i j H U L T, shortPlace V X J i j H ∧ shortModel G B γ X H j U L T Q

def shortBlueprint (G : SharpEMDecoder V) (B γ J : V.obj) :=
  (∀ κ X, V.Ordinal κ → V.sub X κ → V.AtMost X V.omega → ∃ Q, shortTable G B γ J X Q) ∧
    ∀ X Y Q Q' n z t w w' W W',
      shortTable G B γ J X Q → shortTable G B γ J Y Q' → V.mem n V.omega →
      risingTuple V n X z → risingTuple V n Y t → shortPair V B γ n z t w w' →
      V.Map w V.omega W → V.Map w' V.omega W' →
      ∀ c, V.mem c G.C → (V.atPair Q c w ↔ V.atPair Q' c w')

theorem internalBlock.blueprint (h : internalBlock V B γ J f) (b : V.sub B γ)
    (G : SharpEMDecoder V) : shortBlueprint G B γ J := by
  constructor
  · intro κ X o u c
    obtain ⟨i,j,H,p⟩ := h.place o u c
    obtain ⟨U,L,T,Q,r⟩ := p.canonical h b G
    exact ⟨Q,i,j,H,U,L,T,p,r⟩
  intro X Y Q Q' n z t w w' W W' l l'
  obtain ⟨_,_,_,_,_,_,p,r⟩ := l
  obtain ⟨_,_,_,_,_,_,q,s⟩ := l'
  exact h.word_agreement b p q r s

theorem internalBlock.list_model (h : internalBlock V B γ J f) (b : V.sub B γ)
    (G : SharpEMDecoder V) (o : V.Ordinal κ) (r : supportList V κ L F D) :
    ∃ X i j H U K T Q P R, V.sub X κ ∧ V.AtMost X V.omega ∧ shortPlace V X J i j H ∧
      shortModel G B γ X H j U K T Q ∧ V.Product V.omega J P ∧ V.Map R V.omega (V.power P) ∧
      (∀ n, V.mem n V.omega → shortRealizes V (V.app L n) (V.app F n) H (V.app R n) ∧
        sharpEMFrameLater V U (fun x => V.mem x J ∧ V.mem x j) i (V.app L n) (V.app R n)) ∧
      ∀ x, V.mem x X ↔ ∃ n, V.mem n V.omega ∧ ∃ i, V.mem i (V.app L n) ∧ V.app (V.app F n) i = x := by
  obtain ⟨X,s,c,l,e⟩ := r.collect
  obtain ⟨i,j,H,p⟩ := h.place o s c
  obtain ⟨U,K,T,Q,m⟩ := p.canonical h b G
  obtain ⟨P,R,a,v,t⟩ := p.rows (h.frame p.top b m.cut).2.2 r.widths r.rows l
  exact ⟨X,i,j,H,U,K,T,Q,P,R,s,c,p,m,a,v,t,e⟩

theorem omegaOneGood.short_rank (u : omegaOneGood V κ) (w : Woodin V δ)
    (d : V.mem δ κ) (a : Inaccessible V κ) :
    ∃ W : ZFCModel.{0}, Countable W.obj ∧ (∃ ε, Woodin W ε) ∧
      ∃ G : SharpEMDecoder W, ∀ B γ, W.Ordinal γ → W.sub B γ →
        ∃ J F, internalBlock W B γ J F ∧
          sharpEMCompatibility W (W.adjoin B γ) (fun x => W.mem x J) ∧
          shortBlueprint G B γ J := by
  obtain ⟨W,c,z,p⟩ := u.countable_blocks w d a
  obtain ⟨G⟩ := sharp_actual_em_decoder W
  refine ⟨W,c,z,G,?_⟩
  intro B γ o b
  obtain ⟨J,F,h⟩ := p B γ o b
  exact ⟨J,F,h,h.good b,h.blueprint b G⟩

end IU13B2.Dyadic.InternalTree.Loom
