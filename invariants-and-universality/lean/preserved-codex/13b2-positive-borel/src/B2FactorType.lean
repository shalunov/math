import B2FactorRange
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

theorem typeStage.local_read (s : typeStage V δ W H ρ κ A T)
    (p : jointMark V δ W H ρ Z) (h : V.sub H (V.app W δ)) (m : V.Map ρ δ (V.app W δ))
    (e : localMove V δ W Z κ ℓ θ R Y j A)
    (c : columnCover V W ρ τ ℓ) (b : V.mem β ℓ)
    (r : V.mem (V.ordered β x) (V.app W τ)) :
    V.atPair (V.app e.f T) β x ↔ V.atPair H β x := by
  obtain ⟨u,g,f,q⟩ := s.factor_range p m e c
  have w := e.issuer
  have tr := w.v.trans w.h.1.1 (below_top (w.h.1.1.1 _ w.ellδ _ c.high))
  have x₁ := tr _ r _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have bz := tr _ x₁ _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have xz := tr _ x₁ _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have ty := w.el.map_trans w.ty (issuer_below w _ w.ax) s.trans
  have a := graphAt_iff g e.after ty (e.step.1.2 _ s.typeMem).1 (f _ bz).1 (f _ xz).1
  rw [q _ s.typeMem,(f _ bz).2,(f _ xz).2] at a
  have z := (ord_mem w.h.1.1 w.kδ).1 _ w.ωκ _ V.laws.infinity.1.1
  exact a.symm.trans (tagged_column w p.small h z p.left s.column b
    (w.v.mono w.h.1.1 (below_top w.ellδ) c.high _ r))

def typeWindow (G : SharpEMDecoder V) (δ W τ b : V.obj) :=
  V.mem τ b ∧ V.mem b δ ∧
    ∀ β c z, (V.mem β τ ∨ β = τ) → V.mem c G.C → V.Map z V.omega (V.app W β) →
      V.mem (V.ordered β (V.ordered c z)) (V.app W b)

variable {G : SharpEMDecoder V}

theorem typeDiagram.window (t : typeDiagram G δ W X U D H) (l : V.mem τ δ) :
    ∃ b, typeWindow G δ W τ b := by
  obtain ⟨P,q⟩ := t.box l
  obtain ⟨A,r⟩ := V.cartesian (V.succ τ) P
  have a := t.large
  have v := t.stages
  have y := column_product a v (v.ordinals a.1.1 (at_top _ _) _ (inaccessible_no_last_rank a _ l)) q.small r
  have z := rank_pair_mem a v (v.ordinals a.1.1 (at_top _ _) _ l) y
  obtain ⟨b,bd,e⟩ := (v.2 _ (at_top _ _) _).mp z
  have tb := ordinal_in_actual_rank a.1.1 v (below_top bd) (ord_mem a.1.1 l)
    (e _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)))
  have u := v.trans a.1.1 (below_top bd) _ (e _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)))
  exact ⟨b,tb,bd,fun β c z h k m => u _ ((product_entry r _ _).mpr
    ⟨(V.mem_succ _ _).mpr h,q.cells c z β h k m⟩)⟩

end IU13B2.Dyadic.InternalTree.Loom
