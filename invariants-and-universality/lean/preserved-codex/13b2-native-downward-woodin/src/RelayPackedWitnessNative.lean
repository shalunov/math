import RelayResampledNameRosterNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

private def PackChoiceIn (V : ZFCModel.{0}) (X P R H : V.obj) :=
  ∀ x, V.mem x X → ∀ t, V.mem t X → ∀ u, V.mem u X → ∀ v, V.mem v X →
    graphIn V X P x t → graphIn V X R t u → graphIn V X H x v →
    graphIn V X R t v

private theorem packChoiceIn_adm (V : ZFCModel.{0}) :
    Adm V (fun X s => PackChoiceIn V X (s 0) (s 1) (s 2)) := by
  have p := graphIn_adm V 0 3 4 (by decide) (by decide) (by decide)
  have a := graphIn_adm V 1 4 5 (by decide) (by decide) (by decide)
  have h := graphIn_adm V 2 3 6 (by decide) (by decide) (by decide)
  have b := graphIn_adm V 1 4 6 (by decide) (by decide) (by decide)
  refine (p.imp (a.imp (h.imp b)) |>.all 6 |>.all 5 |>.all 4 |>.all 3).congr ?_
  intro X s
  simp (disch := decide) only [PackChoiceIn,Function.update_self,Function.update_of_ne]

/-- Witness extraction for a literal represented relation on whole
model-internal argument tuples. A hit in the target relation yields
a witness represented on the same finite seed. The source choice is
made over the entire original support, not against the one target hit. -/
theorem packed_relation_witness_on_same_seed
    {X Y j D TupleStock P R A z t u a₀ : V.obj}
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (dX : V.mem D X) (aX : V.mem A X) (pX : V.mem P X) (rX : V.mem R X)
    (p : V.Map P D TupleStock)
    (boundR : ∀ t u, V.atPair R t u → V.mem u A)
    (boundFn : ∀ f, V.Map f D A → V.mem f X)
    (non : V.mem a₀ A) (zD : V.mem z (V.app j D)) (tY : V.mem t Y) (uY : V.mem u Y)
    (zt : V.atPair (V.app j P) z t) (tu : V.atPair (V.app j R) t u) :
    ∃ H v, V.Map H D A ∧ V.mem H X ∧ V.mem v (V.app j A) ∧
      V.atPair (V.app j H) z v ∧ V.atPair (V.app j R) t v := by
  classical
  obtain ⟨Q,q⟩ := V.relate D A (push P (V.env R))
    (fun s => ∀ t u, V.atPair (s 2) (s 0) t → V.atPair (s 3) t u → V.atPair (s 3) t (s 1))
    (by sets16410)
  change V.Rel D A Q (fun i v => ∀ t u, V.atPair P i t → V.atPair R t u → V.atPair R t v) at q
  obtain ⟨H,hm,hh⟩ := select q (by
    intro i id
    by_cases hit : ∃ a, V.atPair R (V.app P i) a
    · obtain ⟨v,pv⟩ := hit
      refine ⟨v,boundR _ _ pv,?_⟩
      intro t u it _
      exact map_at p it ▸ pv
    · refine ⟨a₀,non,?_⟩
      intro t u it hu
      exact (hit ⟨u,(map_at p it).symm ▸ hu⟩).elim)
  have hX := boundFn _ hm
  have src : PackChoiceIn V X P R H := by
    intro x xX t tX u uX v vX xt tu xv
    have xp := (graphIn_iff tx pX xX tX).mp xt
    have xh := (graphIn_iff tx hX xX vX).mp xv
    have rr := (graphIn_iff tx rX tX uX).mp tu
    have read := hh _ (pair_domain p xp).1 _ _ xp rr
    exact (graphIn_iff tx rX tX vX).mpr (map_at hm xh ▸ read)
  have trg := (e.transfer3 (packChoiceIn_adm V) pX rX hX).mp src
  have zY := ty _ (e.1.2 _ dX).1 _ zD
  obtain ⟨v,va,zv,_⟩ := seed_image_apply e tx ty dX hX aX hm zD
  have vY := ty _ (e.1.2 _ aX).1 _ va
  refine ⟨H,v,hm,hX,va,zv,(graphIn_iff ty (e.1.2 _ rX).1 tY vY).mp ?_⟩
  exact trg _ zY _ tY _ uY _ vY
    ((graphIn_iff ty (e.1.2 _ pX).1 zY tY).mpr zt)
    ((graphIn_iff ty (e.1.2 _ rX).1 tY uY).mpr tu)
    ((graphIn_iff ty (e.1.2 _ hX).1 zY vY).mpr zv)

end IU13B2.Dyadic.InternalTree.Loom
