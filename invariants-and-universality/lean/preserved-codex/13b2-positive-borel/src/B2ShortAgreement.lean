import B2ShortWindow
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

theorem internalBlock.word_agreement (h : internalBlock V B γ J f) (b : V.sub B γ)
    {G : SharpEMDecoder V} (p : shortPlace V X J i j H) (q : shortPlace V Y J i' j' H')
    (r : shortModel G B γ X H j U L T Q) (s : shortModel G B γ Y H' j' U' L' T' Q')
    (nw : V.mem n V.omega) (x : risingTuple V n X z) (y : risingTuple V n Y t₀)
    (m : shortPair V B γ n z t₀ w w') (l : V.Map w V.omega W) (l' : V.Map w' V.omega W') :
    ∀ c, V.mem c G.C → (V.atPair Q c w ↔ V.atPair Q' c w') := by
  obtain ⟨a,v,d,e⟩ := h.lower p.base q.base
  obtain ⟨k,u,d',e'⟩ := h.higher p.top q.top
  have ok := (h.2.1 _ u).1
  obtain ⟨Z,t⟩ := sharp_marked_stage_exists V (V.adjoin B γ) k ok
  obtain ⟨O,N,F,D,fr,_⟩ := sharp_actual_em_cut_frame ok t
  obtain ⟨_,_,r₀⟩ := r.reading (h.2.1 _ p.top).1
  obtain ⟨_,_,s₀⟩ := s.reading (h.2.1 _ q.top).1
  obtain ⟨_,_,t₁,t₂,A,xy⟩ := m.decode r₀ s₀ l l' x y (h.2.1 _ v).1 (h.clear v)
  intro c g
  obtain ⟨m₁,b₁⟩ := r₀.lift h p.top u d' fr t₁ g
  obtain ⟨m₂,b₂⟩ := s₀.lift h q.top u e' fr t₂ g
  have c' : V.mem c N := (sharp_actual_em_internal_frame_codes G fr.2).symm ▸ g
  have eq := h.reindex b (p.widen h v d u d') (q.widen h v e u e') fr nw x y m₁ m₂ A c c'
  exact (xy c g).1.trans (b₁.trans (eq.trans (b₂.symm.trans (xy c g).2.symm)))

end IU13B2.Dyadic.InternalTree.Loom
