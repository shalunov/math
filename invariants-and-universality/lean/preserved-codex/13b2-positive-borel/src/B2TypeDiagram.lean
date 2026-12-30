import B2TypeTape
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

/-- In the V_η truth frame the first three slots are X, δ and the
    domain ordinal of the type. All later slots are from that domain's
    rank initial segment. Rows use the actual internal parser. -/
structure typeDiagram (G : SharpEMDecoder V) (δ W X U D H : V.obj) : Prop where
  large : Inaccessible V δ
  stages : levels V δ W
  delta : V.mem δ U
  parameter : V.mem X U
  contains : V.sub (V.app W δ) U
  truth : ∃ E, sharpEMTicketFrame V V.empty U G.C E D
  tape : ∀ b, V.mem b H ↔ V.mem b (V.app W δ) ∧ typeKey V V.omega V.empty W G.C U D δ X b

variable {G : SharpEMDecoder V}

theorem typeDiagram.prepare (G : SharpEMDecoder V) (a : Inaccessible V δ)
    (v : levels V δ W) (o : V.Ordinal θ) (e : V.mem δ θ)
    (l : levels V θ R) (x : V.mem X (V.app R θ)) :
    ∃ D H, typeDiagram G δ W X (V.app R θ) D H := by
  obtain ⟨E,_,_,D,_,_,t,_⟩ := sharp_actual_em_literal_frame_rows G (V.app R θ) V.empty
  obtain ⟨H,b⟩ := typeKey.cut V W G.C (V.app R θ) D δ X
  refine ⟨D,H,a,v,l.ordinals o (at_top _ _) _ e,x,?_,⟨E,t⟩,?_⟩
  · rw [←l.agree v o (below_top e) (at_top _ _)]
    exact l.mono o (at_top _ _) e
  exact b

theorem typeDiagram.bound (t : typeDiagram G δ W X U D H) : V.sub H (V.app W δ) :=
  fun _ p => ((t.tape _).mp p).1

theorem typeDiagram.test (t : typeDiagram G δ W X U D H)
    (b : V.mem β δ) (g : V.mem c G.C) (z₀ : V.Map z V.omega (V.app W β)) :
    V.atPair H β (V.ordered c z) ↔ typeTrial V V.omega V.empty U D δ X β c z := by
  have o := t.large.1.1
  have v := t.stages
  have l := v.trans o (at_top _ _)
  have code := l _ (column_codes G t.large v) _ g
  have graph := rank_map_mem t.large v (rank_omega_mem t.large v) (column_level v b) z₀
  constructor
  · intro h
    obtain ⟨_,u,_,k,f,_,_,_,_,⟨_,rfl,y⟩,p⟩ := (t.tape _).mp h
    obtain ⟨rfl,a⟩ := ordered_inj y
    obtain ⟨rfl,rfl⟩ := ordered_inj a
    exact p
  intro p
  obtain ⟨_,m⟩ := v.1
  exact (t.tape _).mpr ⟨rank_limit_closed_ordered v o (inaccessible_no_last_rank t.large)
    (v.ordinals o (at_top _ _) _ b) (rank_limit_closed_ordered v o (inaccessible_no_last_rank t.large)
      code graph),β,_,c,z,b,(m.2 _ (below_top b)).2,g,z₀,⟨_,rfl,rfl⟩,p⟩

end IU13B2.Dyadic.InternalTree.Loom
