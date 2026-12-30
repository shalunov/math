import B2ShortPlace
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

def shortRealizes (V : ZFCModel.{0}) (n z h t : V.obj) :=
  ∀ k, V.mem k n → V.app t k = V.app h (V.app z k)

theorem shortPlace.transport (h : shortPlace V X J i j H)
    (a : V.sub j U) (b : risingTuple V n X z) :
    ∃ t, shortRealizes V n z H t ∧
      sharpEMFrameLater V U (fun x => V.mem x J ∧ V.mem x j) i n t := by
  obtain ⟨P,p⟩ := V.cartesian n J
  obtain ⟨t,m,_,e⟩ := internal_compose_graph b.1 h.map p
  have eq : shortRealizes V n z H t := fun k v =>
    map_at m ((e _ _).mpr ⟨_,(b.1.2 _ v).2,(h.map.2 _ (b.1.2 _ v).1).2⟩)
  have r k (v : V.mem k n) : ¬V.mem (V.app t k) i ∧ V.mem (V.app t k) j :=
    (eq _ v).symm ▸ h.inside _ (b.1.2 _ v).1
  refine ⟨t,eq,⟨m.1,fun k v => ⟨a _ (r k v).2,(m.2 _ v).2⟩⟩,
    fun k v => ⟨⟨(m.2 _ v).1,(r k v).2⟩,(r k v).1⟩,?_⟩
  intro k l x y d
  rw [eq _ x,eq _ y]
  exact (h.order _ _ (b.1.2 _ x).1 (b.1.2 _ y).1).mpr (b.2 _ _ x y d)

def supportAssignment (V : ZFCModel.{0}) (A i n z t H K a b : V.obj) :=
  ∀ p, V.mem p V.omega → (V.app a p = V.app b p ∧ (V.app a p = A ∨ V.mem (V.app a p) i)) ∨
    ∃ k, V.mem k n ∧ V.app H (V.app z k) = V.app a p ∧ V.app K (V.app t k) = V.app b p

theorem internalBlock.reindex (h : internalBlock V B γ J f) (b : V.sub B γ)
    (p : shortPlace V X J i j H) (q : shortPlace V Y J i j K)
    (fr : sharpEMCutFrame V (V.adjoin B γ) j U L R E D)
    (w : V.mem n V.omega) (x : risingTuple V n X z) (y : risingTuple V n Y t₀)
    (a₁ : V.Map a V.omega U) (a₂ : V.Map r V.omega U)
    (u : supportAssignment V (V.adjoin B γ) i n z t₀ H K a r) :
    ∀ c, V.mem c R → (V.atPair D c a ↔ V.atPair D c r) := by
  have s := (h.frame p.top b (sharp_actual_em_order_last fr.1.2)).2.2
  obtain ⟨v,e,m⟩ := p.transport s x
  obtain ⟨v',e',m'⟩ := q.transport s y
  apply (h.good b).2 j p.top _ _ _ _ _ fr i ⟨p.base,p.high⟩ n w v v' m m' a r a₁ a₂
  intro k l
  rcases u k l with d|⟨c,g,o,o'⟩
  · exact .inl d
  exact .inr ⟨c,g,(e _ g).trans o,(e' _ g).trans o'⟩

end IU13B2.Dyadic.InternalTree.Loom
