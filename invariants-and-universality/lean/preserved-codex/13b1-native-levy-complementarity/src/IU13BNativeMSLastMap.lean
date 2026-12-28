import IU13BNativeMSMeasureMap

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M : ZFCModel.{0}}

theorem measure_map_keeps_last {k U n m X Y X' Y' μ η μ' η' p q : M.obj}
    (hU : Ultra M k U) (px : M.Map p X Y) (qx : M.Map q X' Y')
    (hX : ∀ a, M.mem a X ↔ M.Map a n k) (hY : ∀ a, M.mem a Y ↔ M.Map a m k)
    (hX' : ∀ a, M.mem a X' ↔ M.Map a (M.succ n) k)
    (hY' : ∀ a, M.mem a Y' ↔ M.Map a (M.succ m) k)
    (Fμ : PowerFilter M X μ) (Fη : PowerFilter M Y η)
    (Sμ : PowerScope M n k μ) (Sη : PowerScope M m k η)
    (stepμ : FiniteSuccSpec M n U μ X' μ') (stepη : FiniteSuccSpec M m U η Y' η')
    (pp : MeasuresBy M X Y μ η p)
    (compatible : ∀ a b t t', M.mem a X → M.mem b k → M.mem t X' → M.mem t' Y' →
      AppendAt M n a b t → AppendAt M m (M.app p a) b t' → M.app q t = t') :
    MeasuresBy M X' Y' μ' η' q := by
  intro D C dY e
  obtain ⟨K,hK⟩ := M.cut Y (push U (push D (M.env m)))
    (fun s => ∃ B, M.mem B (s 1) ∧ ∀ b, M.mem b B → ∃ t,
      M.mem t (s 2) ∧ AppendAt M (s 3) (s 0) b t) (by unfold AppendAt; sets16410)
  change ∀ a, M.mem a K ↔ M.mem a Y ∧ LargePred M U (fun b => ∃ t, M.mem t D ∧
    AppendAt M m a b t) at hK
  obtain ⟨L,hL⟩ := M.cut X (push U (push C (M.env n)))
    (fun s => ∃ B, M.mem B (s 1) ∧ ∀ b, M.mem b B → ∃ t,
      M.mem t (s 2) ∧ AppendAt M (s 3) (s 0) b t) (by unfold AppendAt; sets16410)
  change ∀ a, M.mem a L ↔ M.mem a X ∧ LargePred M U (fun b => ∃ t, M.mem t C ∧
    AppendAt M n a b t) at hL
  have sx : M.sub C X' := fun t ht => ((e _).mp ht).1
  have expand (base support ν D K δ : M.obj)
      (bs : ∀ t, M.mem t base ↔ M.Map t δ k)
      (fil : PowerFilter M base ν) (sc : PowerScope M δ k ν)
      (st : FiniteSuccSpec M δ U ν support D)
      {E : M.obj} (es : M.sub E support)
      (kc : ∀ a, M.mem a K ↔ M.mem a base ∧
        LargePred M U (fun b => ∃ t, M.mem t E ∧ AppendAt M δ a b t)) :
      M.mem E D ↔ M.mem K ν := by
    rw [st]
    constructor
    · rintro ⟨_,A,ha,p⟩
      exact fil.2.2 _ _ ha (fun a aa => (kc _).mpr
        ⟨(bs _).mpr (sc _ _ ha aa),p _ aa⟩) (fun a aa => ((kc a).mp aa).1)
    · intro h
      exact ⟨es,K,h,fun a ha => ((kc _).mp ha).2⟩
  have match_rows a (ax : M.mem a X) :
      LargePred M U (fun b => ∃ t, M.mem t C ∧ AppendAt M n a b t) ↔
      LargePred M U (fun b => ∃ t, M.mem t D ∧ AppendAt M m (M.app p a) b t) := by
    constructor
    · rintro ⟨B,hB,z⟩
      refine ⟨B,hB,fun b hb => ?_⟩
      obtain ⟨t,ct,at'⟩ := z _ hb
      obtain ⟨xt,t',qt,dt⟩ := (e t).mp ct
      obtain ⟨v,mv,av⟩ := appendAt_exists ((hY _).mp (px.2 _ ax).1)
        (hU.sets _ hB _ hb)
      have eq := compatible _ _ _ _ ax (hU.sets _ hB _ hb) xt ((hY' _).mpr mv) at' av
      exact ⟨v,((map_at qx qt).symm.trans eq) ▸ dt,av⟩
    · rintro ⟨B,hB,z⟩
      refine ⟨B,hB,fun b hb => ?_⟩
      obtain ⟨t',dt,at'⟩ := z _ hb
      obtain ⟨v,mv,av⟩ := appendAt_exists ((hX _).mp ax) (hU.sets _ hB _ hb)
      have vx := (hX' _).mpr mv
      have eq := compatible _ _ _ _ ax (hU.sets _ hB _ hb) vx (dY _ dt) av at'
      exact ⟨v,(e _).mpr ⟨vx,t',eq ▸ (qx.2 _ vx).2,dt⟩,av⟩
  have he a : M.mem a L ↔ M.mem a X ∧ M.mem (M.app p a) K := by
    rw [hL,hK]
    exact ⟨fun ⟨ax,h⟩ => ⟨ax,(px.2 _ ax).1,(match_rows _ ax).mp h⟩,
      fun ⟨ax,_,h⟩ => ⟨ax,(match_rows _ ax).mpr h⟩⟩
  exact (expand _ _ _ _ _ _ hX Fμ Sμ stepμ sx hL).trans
    ((measuresBy_predicate px pp (fun a ha => ((hK a).mp ha).1) he).trans
      (expand _ _ _ _ _ _ hY Fη Sη stepη dY hK).symm)

end IU13B1.Large
