import RelayFiniteSeedAmalgamNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom

/-- Re-express an actual evaluation at one finite support on a greater
support which projects to it. Both supports are original finite words;
the new name is the actual composition of the original name with the
source coordinate projection, not a new arbitrary witness. -/
theorem resample_same_extender_factor
    {V : ZFCModel.{0}} {δ W X Y j κ Base ell C I F n m D E z t p A f u : V.obj}
    (i : Inaccessible V δ) (h : levels V δ W) (e : Elementary V X Y j)
    (tx : V.isTrans X) (ty : V.isTrans Y) (inc : V.sub (V.app W δ) X)
    (κδ : V.mem κ δ) (ωκ : V.mem V.omega κ) (baseX : V.mem Base X)
    (fix : ∀ u, V.mem u κ → V.app j u = u)
    (stock : SeedTable V X Y j C I F)
    (covers : ∀ L, V.mem L C → V.mem (V.power L) X)
    (dC : V.mem D C) (eC : V.mem E C) (dδ : V.mem D (V.app W δ))
    (eδ : V.mem E (V.app W δ)) (d : SupportStock V m Base D) (g : SupportStock V n Base E)
    (nn : V.mem n V.omega) (mn : V.mem m V.omega)
    (pm : V.Map p n m) (zm : V.Map z m ell) (tm : V.Map t n ell)
    (pr : ComposedGraph V p z t) (zi : V.mem z (V.app j D))
    (fx : V.mem f X) (fm : V.Map f E A) (ax : V.mem A X)
    (bounded : ∀ a, V.Map a D A → V.mem a X)
    (tu : V.atPair (V.app j f) t u) :
    ∃ a P, V.mem a X ∧ V.Map a D A ∧ V.atPair (V.app j a) z u ∧
      V.Map P D E ∧ (∀ x, V.mem x D → ComposedGraph V p x (V.app P x)) ∧ ComposedGraph V P f a := by
  obtain ⟨P,w,Pm,PX,shape,wm,zw,ev,_⟩ :=
    finite_extender_coordinate_coherence i h e tx ty inc κδ ωκ baseX fix stock covers
      dC eC dδ eδ d g nn mn pm zm zi
  have eq : w = t := model_word_eq_of_eval wm tm (by
    intro x xn
    have q := (pr _ _).mpr ⟨_,(pm.2 _ xn).2,(zm.2 _ (pm.2 _ xn).1).2⟩
    exact (ev _ xn).trans (map_at tm q).symm)
  subst w
  obtain ⟨q,qp⟩ := V.cartesian D A
  obtain ⟨a,am,_,comp⟩ := internal_compose_graph Pm fm qp
  have aX := bounded _ am
  have zY := ty _ (e.1.2 _ (inc _ dδ)).1 _ zi
  obtain ⟨w,wE,_,unique⟩ := seed_image_apply e tx ty (inc _ dδ) PX (inc _ eδ) Pm zi
  have w_eq : w = t := (unique _ zw).symm
  have tY := ty _ (e.1.2 _ (inc _ eδ)).1 _ (w_eq ▸ wE)
  have uY := ty _ (e.1.2 _ ax).1 _ ((pair_domain
    ((mapInRank_iff ty (e.1.2 _ (inc _ eδ)).1 (e.1.2 _ ax).1 (e.1.2 _ fx).1).mp
      ((e.transfer3 (mapInRank_adm V) (inc _ eδ) ax fx).mp
        ((mapInRank_iff tx (inc _ eδ) ax fx).mpr fm))) tu).2)
  exact ⟨a,P,aX,am,elementary_composite_seed e tx ty PX fx aX comp zY tY uY zw tu,Pm,shape,comp⟩

end IU13B2.Dyadic.InternalTree.Loom
