import RelayExtenderCutoffNative
import RelayGStarWordNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom

/-- The actual coordinate projection on complete finite-function
stocks. Its entire graph is constructed inside the original Woodin rank. -/
theorem actual_support_coordinate_projection
    {V : ZFCModel.{0}} {δ W n m κ D E p : V.obj}
    (i : Inaccessible V δ) (h : levels V δ W)
    (q : V.Map p n m) (ds : SupportStock V m κ D) (es : SupportStock V n κ E)
    (dδ : V.mem D (V.app W δ)) (eδ : V.mem E (V.app W δ)) :
    ∃ P, V.Map P D E ∧ V.mem P (V.app W δ) ∧
      ∀ f, V.mem f D → ComposedGraph V p f (V.app P f) := by
  obtain ⟨CP,cp⟩ := V.cartesian n κ
  obtain ⟨Wk,t⟩ := V.relate D E (V.env p)
    (fun s => ComposedGraph V (s 2) (s 0) (s 1)) (by unfold ComposedGraph; sets16410)
  change V.Rel D E Wk (fun f g => ComposedGraph V p f g) at t
  obtain ⟨pw,rows⟩ := t.map (by
    intro f fd
    have mf := supportMap_iff.mp ((ds _).mp fd)
    obtain ⟨z,mz,_,co⟩ := internal_compose_graph q mf cp
    refine ⟨z,(es _).mpr (supportMap_iff.mpr mz),co,?_⟩
    intro w _ h'
    exact V.laws.ext _ _ (fun x => by
      constructor
      · intro xw
        have mw := supportMap_iff.mp ((es _).mp ‹V.mem w E›)
        obtain ⟨u,hu,rfl⟩ := mw.1 _ xw
        exact (co _ _).mpr ((h' _ _).mp xw)
      · intro xz
        obtain ⟨u,hu,rfl⟩ := mz.1 _ xz
        exact (h' _ _).mpr ((co _ _).mp xz)))
  obtain ⟨P,prod⟩ := V.cartesian D E
  have pδ := limit_rank_product_object i h dδ eδ prod
  have ppδ := rank_limit_power_closed h i.1.1 (inaccessible_no_last_rank i) pδ
  have inP : V.mem Wk (V.power P) := (V.laws.power_spec _ _).mpr fun x hx =>
    (prod _).mpr (t.1 _ hx)
  exact ⟨Wk,pw,h.trans i.1.1 (at_top _ _) _ ppδ _ inP,rows⟩

/-- A genuine rank embedding fixing all ordinals below κ fixes actual
finite index maps pointwise, even for nonstandard internal lengths. -/
theorem elementary_fixes_support_indices
    {V : ZFCModel.{0}} {X Y j κ n m p : V.obj}
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (nx : V.mem n X) (mx : V.mem m X) (px : V.mem p X)
    (nk : V.mem n κ) (mk : V.mem m κ) (ko : V.Ordinal κ)
    (fix : ∀ x, V.mem x κ → V.app j x = x)
    (pm : V.Map p n m) :
    V.app j p = p := by
  have jp := ((mapInRank_iff ty (e.1.2 _ nx).1 (e.1.2 _ mx).1 (e.1.2 _ px).1).mp
    ((e.transfer3 (mapInRank_adm V) nx mx px).mp ((mapInRank_iff tx nx mx px).mpr pm)))
  rw [fix _ nk,fix _ mk] at jp
  refine model_word_eq_of_eval jp pm ?_
  intro u un
  have uk := ko.1 _ nk _ un
  have pu := (pm.2 _ un)
  have pk := ko.1 _ mk _ pu.1
  have ux := tx _ nx _ un
  have vx := tx _ mx _ pu.1
  have rr := (e.transfer3 (graphIn_adm V 0 1 2 (by decide) (by decide) (by decide)) px ux vx).mp
    ((graphIn_iff tx px ux vx).mpr pu.2)
  have re := (graphIn_iff ty (e.1.2 _ px).1 (e.1.2 _ ux).1 (e.1.2 _ vx).1).mp rr
  rw [fix _ uk, fix _ pk] at re
  exact map_at jp re

end IU13B2.Dyadic.InternalTree.Loom
