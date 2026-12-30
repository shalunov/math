import B2SpanExtension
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
variable {δ i j m n d e χ κ z r w t₀ I J E C : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}

structure spanTape (M : Presentation O) (π J I K L b W B i : V.obj) : Prop where
  pattern : ∃ Z, V.Product V.omega V.omega Z ∧ V.Product V.omega Z W
  above : V.mem V.omega i
  mark : ∃ α X R β f T u, V.mem α i ∧ V.mem β i ∧
    Marked V α X R β f B T u (decisionRoot M π J I K L b W)

theorem spanTape.codes (h : spanTape M π J I K L b W B i) (v : O.valid q)
    (nw : V.mem n V.omega) (mw : V.mem m V.omega) (p : V.Product V.omega m F)
    (fm : V.Map f n F) : ∃ α β u v, decisionCodes M π J I K L b W B i q f α β u v := by
  obtain ⟨α,X,R,β,g,T,t,o,l,mk⟩ := h.mark
  have packet : markedPacket M α X R β g B T t (V.ordered π (V.ordered J I))
      (V.ordered K L) (V.ordered b (V.power W)) := mk
  obtain ⟨pc,_,_,_,bp⟩ := packet.fields
  obtain ⟨u,au,uq⟩ := mk.total _ (mk.trans _ pc _ ((M.valid _).mpr v))
  obtain ⟨Z,z,mz⟩ := h.pattern
  have bound : V.mem f (V.power W) := by
    apply (V.laws.power_spec _ _).mpr
    intro y yf
    obtain ⟨x,xn,rfl⟩ := fm.1 _ yf
    obtain ⟨a,b,w,t,e⟩ := (p _).mp (fm.2 _ xn).1
    exact (product_entry mz _ _).mpr ⟨V.omega_ord.1 _ nw _ xn,
      e.symm ▸ (product_entry z a b).mpr ⟨w,V.omega_ord.1 _ mw _ t⟩⟩
  obtain ⟨j,aj,eq⟩ := mk.total _ (mk.trans _ (decisionPair mk.trans bp).2 _ bound)
  exact ⟨α,β,u,j,⟨o,l,h.above⟩,au,aj,X,R,g,T,t,mk,uq,eq⟩

theorem graphSpans.tape (h : graphSpans V) (a : allLiteralTails V)
    (M : Presentation O) (π J I K L b : V.obj) :
    ∃ W B i κ χ, spanTape M π J I K L b W B i ∧ graphSpan V B i κ χ V.omegaOne := by
  obtain ⟨Z,z⟩ := V.cartesian V.omega V.omega
  obtain ⟨W,f⟩ := V.cartesian V.omega Z
  obtain ⟨α,X,R,β,g,B,T,u,_,m,_,_⟩ := a.everySet (decisionRoot M π J I K L b W)
  obtain ⟨k,ok,q⟩ := move_bound m.addresses.square.1 m.addresses.ord
  obtain ⟨i,κ,χ,r,s⟩ := h B β m.addresses.ord m.bounded _ _ V.laws.omegaOne_spec.1.1 ok
  exact ⟨W,B,i,κ,χ,⟨⟨Z,z,f⟩,s.above,α,X,R,β,g,T,u,(q i s.anchor r).1,
    (q i s.anchor r).2,m⟩,s⟩

end IU13B2.Dyadic.InternalTree.Loom
