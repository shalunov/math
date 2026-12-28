import RelayExtenderFiniteStockNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {δ W A B P : V.obj}

private theorem bounded_pair_step {α x y : V.obj}
    (h : levels V δ W) (next : V.mem (V.succ α) (V.succ δ))
    (hx : V.mem x (V.app W α)) (hy : V.mem y (V.app W α)) :
    V.mem (V.pair x y) (V.app W (V.succ α)) :=
  (h.2 _ next _).mpr ⟨α,at_top _ _,fun z hz =>
    ((V.laws.pair_spec x y z).mp hz).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)⟩

theorem limit_rank_product_object (i : Inaccessible V δ) (h : levels V δ W)
    (aδ : V.mem A (V.app W δ)) (bδ : V.mem B (V.app W δ))
    (q : V.Product A B P) : V.mem P (V.app W δ) := by
  obtain ⟨α,al,a⟩ := (h.2 _ (at_top _ _) _).mp aδ
  obtain ⟨β,bl,b⟩ := (h.2 _ (at_top _ _) _).mp bδ
  have o := i.1.1
  obtain ⟨γ,gd,aa,bb⟩ : ∃ γ, V.mem γ δ ∧ V.sub A (V.app W γ) ∧ V.sub B (V.app W γ) := by
    rcases o.2.2 _ _ al bl with eq|lt|lt
    · subst β
      exact ⟨α,al,a,b⟩
    · exact ⟨β,bl,fun z zA => h.mono o (below_top bl) lt _ (a z zA),b⟩
    · exact ⟨α,al,a,fun z zB => h.mono o (below_top al) lt _ (b z zB)⟩
  have g₁ := inaccessible_no_last_rank i _ gd
  have g₂ := inaccessible_no_last_rank i _ g₁
  refine (h.2 _ (at_top _ _) _).mpr ⟨_,g₂,?_⟩
  intro z zp
  obtain ⟨x,y,hx,hy,rfl⟩ := (q _).mp zp
  have xx := bounded_pair_step h (below_top g₁) (aa _ hx) (aa _ hx)
  have xy := bounded_pair_step h (below_top g₁) (aa _ hx) (bb _ hy)
  exact bounded_pair_step h (below_top g₂) xx xy

/-- The actual full stock of all interpreted length-n seeds from
an ordinal κ is produced below Vδ, as is its powerset. This applies
to all internal lengths, including nonstandard model naturals. -/
theorem ordinal_extender_support_stock (i : Inaccessible V δ) (h : levels V δ W)
    {κ n : V.obj} (k : V.mem κ δ) (nn : V.mem n V.omega) :
    ∃ D, V.mem D (V.app W δ) ∧ V.mem (V.power D) (V.app W δ) ∧
      ∀ f, V.mem f D ↔ V.Map f n κ := by
  have nd := i.1.1.1 _ i.2.1 _ nn
  have vr := h.ordinals i.1.1 (at_top _ _)
  obtain ⟨P,p⟩ := V.cartesian n κ
  exact actual_bounded_extender_function_stock h i p
    (limit_rank_product_object i h (vr _ nd) (vr _ k) p)

end IU13B2.Dyadic.InternalTree.Loom
