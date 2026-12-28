import RelayExtenderProjectionImageNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom

/-- The same actual Woodin-derived finite section family has the
extender coherence equation for every original coded coordinate
selection between supports. Projection in the target is the exact
same coordinate selection, not a different choice of target seed. -/
theorem finite_extender_coordinate_coherence
    {V : ZFCModel.{0}} {δ W X Y j κ Base ell C I F n m D E z p : V.obj}
    (i : Inaccessible V δ) (h : levels V δ W) (e : Elementary V X Y j)
    (tx : V.isTrans X) (ty : V.isTrans Y) (inc : V.sub (V.app W δ) X)
    (κδ : V.mem κ δ) (ωκ : V.mem V.omega κ) (baseX : V.mem Base X)
    (fix : ∀ u, V.mem u κ → V.app j u = u)
    (stock : SeedTable V X Y j C I F)
    (covers : ∀ L, V.mem L C → V.mem (V.power L) X)
    (dC : V.mem D C) (eC : V.mem E C)
    (dδ : V.mem D (V.app W δ)) (eδ : V.mem E (V.app W δ))
    (d : SupportStock V m Base D) (f : SupportStock V n Base E)
    (nn : V.mem n V.omega) (mn : V.mem m V.omega)
    (pm : V.Map p n m) (pz : V.Map z m ell)
    (zi : V.mem z (V.app j D)) :
    ∃ P w, V.Map P D E ∧ V.mem P X ∧ (∀ x, V.mem x D → ComposedGraph V p x (V.app P x)) ∧ V.Map w n ell ∧
      V.atPair (V.app j P) z w ∧
      (∀ x, V.mem x n → V.app w x = V.app z (V.app p x)) ∧
      ∀ B, V.sub B E → ∃ A,
        (∀ x, V.mem x A ↔ V.mem x D ∧ V.mem (V.app P x) B) ∧
        (V.mem A (V.app F (V.ordered D z)) ↔ V.mem B (V.app F (V.ordered E w))) := by
  have ko := ord_mem i.1.1 κδ
  have nk := ko.1 _ ωκ _ nn
  have mk := ko.1 _ ωκ _ mn
  have nd := i.1.1.1 _ κδ _ nk
  have md := i.1.1.1 _ κδ _ mk
  have v := h.ordinals i.1.1 (at_top _ _)
  have nδ := v _ nd
  have mδ := v _ md
  have nX := inc _ nδ
  have mX := inc _ mδ
  have D_X := inc _ dδ
  have E_X := inc _ eδ
  obtain ⟨Q,Qp⟩ := V.cartesian n m
  have Qδ := limit_rank_product_object i h nδ mδ Qp
  have powQ := rank_limit_power_closed h i.1.1 (inaccessible_no_last_rank i) Qδ
  have pδ := h.trans i.1.1 (at_top _ _) _ powQ p
    ((V.laws.power_spec _ _).mpr fun w wp => by
      obtain ⟨u,un,rfl⟩ := pm.1 _ wp
      exact (Qp _).mpr ⟨u,_,un,(pm.2 _ un).1,rfl⟩)
  obtain ⟨P,Pm,Pδ,shape⟩ := actual_support_coordinate_projection i h pm d f dδ eδ
  have PX := inc _ Pδ
  obtain ⟨w,wE,zw,carry⟩ := stock.coherent_projection e tx ty covers dC eC PX Pm zi
  have zY := ty _ (e.1.2 _ D_X).1 _ zi
  have wY := ty _ (e.1.2 _ E_X).1 _ wE
  have g := (elementary_full_function_space e tx ty nX baseX E_X
    (fun t => (f t).trans supportMap_iff) _ wY).mp wE
  rw [fix _ nk] at g
  have ev := elementary_projection_seed_exact e tx ty (inc _ pδ) PX Pm shape nX mX nk mk ko fix
    pm pz g zY wY zw
  have wm : V.Map w n ell :=
    ⟨g.1,fun x hx => ⟨by rw [ev x hx]; exact (pz.2 _ (pm.2 _ hx).1).1,(g.2 _ hx).2⟩⟩
  exact ⟨P,w,Pm,PX,shape,wm,zw,ev,carry⟩

end IU13B2.Dyadic.InternalTree.Loom
