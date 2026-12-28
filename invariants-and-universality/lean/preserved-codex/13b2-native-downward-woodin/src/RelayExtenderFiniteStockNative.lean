import RelayWoodinSeedMountNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {δ W a : V.obj}

theorem rank_limit_power_closed (v : levels V δ W) (_o : V.Ordinal δ)
    (lim : ∀ t, V.mem t δ → V.mem (V.succ t) δ)
    (aδ : V.mem a (V.app W δ)) :
    V.mem (V.power a) (V.app W δ) := by
  obtain ⟨α,al,sub⟩ := (v.2 _ (at_top _ _) _).mp aδ
  have next := lim _ al
  refine (v.2 _ (at_top _ _) _).mpr ⟨V.succ α,next,?_⟩
  intro x xp
  exact (v.2 _ (below_top next) _).mpr ⟨α,at_top _ _,fun z hz =>
    sub _ (((V.laws.power_spec _ _).mp xp) _ hz)⟩

/-- Construct the full set of model-functions over the actual finite
support, with its powerset inside the original Woodin rank, once the
bounded product carrier is supplied. No external finiteness needed. -/
theorem actual_bounded_extender_function_stock (v : levels V δ W) (i : Inaccessible V δ)
    {n A P : V.obj} (p : V.Product n A P) (pδ : V.mem P (V.app W δ)) :
    ∃ D, V.mem D (V.app W δ) ∧ V.mem (V.power D) (V.app W δ) ∧
      ∀ f, V.mem f D ↔ V.Map f n A := by
  obtain ⟨Q,r⟩ := V.cut (V.power P) (push n (V.env A))
    (fun s => ∀ i, V.mem i (s 1) → ∃ a, V.mem a (s 2) ∧ V.atPair (s 0) i a ∧
      ∀ b, V.mem b (s 2) → V.atPair (s 0) i b → b = a) (by sets16410)
  change ∀ f, V.mem f Q ↔ V.mem f (V.power P) ∧
    (∀ i, V.mem i n → ∃ a, V.mem a A ∧ V.atPair f i a ∧
      ∀ b, V.mem b A → V.atPair f i b → b = a) at r
  have pow := rank_limit_power_closed v i.1.1 (inaccessible_no_last_rank i) pδ
  have pp := rank_limit_power_closed v i.1.1 (inaccessible_no_last_rank i) pow
  have qδ := v.trans i.1.1 (at_top _ _) _ pp Q
    ((V.laws.power_spec _ _).mpr fun f hf => ((r f).mp hf).1)
  have qpow := rank_limit_power_closed v i.1.1 (inaccessible_no_last_rank i) qδ
  refine ⟨Q,qδ,qpow,?_⟩
  intro f
  constructor
  · intro fq
    obtain ⟨rf,mf⟩ := (r _).mp fq
    have rel : V.Rel n A f (V.atPair f) := by
      refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
      intro t tf
      exact (p _).mp (((V.laws.power_spec _ _).mp rf) _ tf)
    exact (rel.map mf).1
  · intro mf
    refine (r _).mpr ⟨(V.laws.power_spec _ _).mpr ?_,?_⟩
    · intro t tf
      obtain ⟨x,xn,rfl⟩ := mf.1 _ tf
      exact (p _).mpr ⟨x,V.app f x,xn,(mf.2 _ xn).1,rfl⟩
    · intro x hx
      have read := mf.2 _ hx
      exact ⟨_,read.1,read.2,fun _ _ hit => (map_at mf hit).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
