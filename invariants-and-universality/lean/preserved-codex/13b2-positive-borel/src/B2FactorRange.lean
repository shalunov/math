import B2TypeStage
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

theorem typeStage.factor_range (s : typeStage V δ W H ρ κ A T)
    (p : jointMark V δ W H ρ Z) (m : V.Map ρ δ (V.app W δ))
    (e : localMove V δ W Z κ ℓ θ R Y j A)
    (c : columnCover V W ρ τ ℓ) :
    ∃ b, Elementary V e.T (V.app j A) b ∧
      (∀ x, V.mem x (V.app W τ) → V.mem x e.T ∧ V.app b x = x) ∧
      ∀ x, V.mem x A → V.app b (V.app e.f x) = V.app j x := by
  obtain ⟨r,D,u,k,d,a,t⟩ := s.addresses
  obtain ⟨b,g,o,f⟩ := e.long_factor (s.trans _ s.crit)
  have w := e.issuer
  have tx := w.r.trans w.θo (at_top _ _)
  have sub := tx _ (issuer_below w _ w.ax)
  have map := elementary_literal_map_image e.step s.trans e.after k d u a
  have lift := elementary_literal_map_image w.el tx w.ty (sub _ k) (sub _ d) (sub _ u) a
  have ty := w.el.map_trans w.ty (issuer_below w _ w.ax) s.trans
  have rj := (e.step.1.2 _ u).1
  have dj := (e.step.1.2 _ d).1
  have q := (e.step.mem_iff s.crit k).mpr (at_top _ _)
  have ord := (ord_mem w.h.1.1 w.kδ).1 _ w.ωκ
  have one := ord _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  refine ⟨b,g,fixed_on_covered e.after g (w.v.trans w.h.1.1
    (below_top (w.h.1.1.1 _ w.ellδ _ c.high))) ?_,f⟩
  intro x y
  obtain ⟨i,il,ri,ix⟩ := c.full _ y
  have ev : V.atPair (V.app j r) i x :=
    (tagged_column w p.small (enum_subset w.h w.v m) one p.right t il ix).mpr ri
  have mi := (e.jumps s.crit).2.1 _ il
  have ki := (e.step.map_ordinal e.after k (ordinal_succ_native (ord_mem w.h.1.1 w.kδ))).1 _ q _ mi
  obtain ⟨z,h⟩ := map.2 i ki
  have zt := e.after _ dj _ z
  have lifted := (graphAt_iff g e.after ty rj (o _ il).1 zt).mpr h
  rw [f _ u,(o _ il).2] at lifted
  exact ⟨_,zt,(map_at lift lifted).symm.trans (map_at lift ev)⟩

end IU13B2.Dyadic.InternalTree.Loom
