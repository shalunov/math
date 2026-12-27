import MatchResidual

/-!
Resampling preserves each internal full event. Split off the distinguished
row, read the complement from the original array and read the removed row
from a singleton array indexed by zero. The resulting array is the actual
internal update supplied by SupportStep872.
-/
namespace IU872.ZF
universe u
variable {V : Type u}

namespace Ops.Model
variable {M : Ops V} (h : M.Model)

private theorem swap_pull {I J e g : V} (si : M.Sub I M.N) (sj : M.Sub J M.N)
    (fe : M.Injects e I J)
    (fg : M.IsFun g (h.space J h.tape) (h.space I h.tape))
    (eg : ∀ y x, M.App g y x → M.Takes e x y)
    {p : M.El (h.space I h.tape) → Prop} (full : M.AE I (h.space I h.tape) p) :
    M.AE J (h.space J h.tape) (fun y => p (fg.eval y)) := by
  refine (h.ae_take si sj fe (p := p) (q := fun y => p (fg.eval y)) ?_).mp full
  intro x y xy
  have eq : x = fg.eval y :=
    Subtype.ext (h.take_unique fe (h.space_iff.mp x.property)
      (h.space_iff.mp (fg.eval y).property) xy (eg _ _ (fg.rep.2 y)))
  rw [eq]

include h in
theorem swap_single_sub : M.Sub (M.succ M.zero) M.N :=
  (h.nat_props (h.ind.2 _ h.ind.1)).1

end Ops.Model

namespace ZFAD
variable {R : V → V → Prop} (z : ZFAD R)
variable {I i : V}

set_option maxHeartbeats 3000000

/-- The outer array retains every old row. For almost every such array,
the updated array satisfies p for almost every independent new row. -/
theorem swap_ae (si : z.ops.Sub I z.ops.N) (hi : R i I)
    {p : z.ops.El (z.model.space I z.model.tape) → Prop}
    (cp : z.ops.Internal (z.model.space I z.model.tape) p)
    (full : z.ops.AE I (z.model.space I z.model.tape) p) :
    z.ops.AE I (z.model.space I z.model.tape) fun x =>
      z.ops.AE (z.ops.succ z.ops.zero) (z.model.space (z.ops.succ z.ops.zero) z.model.tape)
        fun r => ∃ t, ∃ w : z.ops.El (z.model.space I z.model.tape),
          z.ops.App r.val z.ops.zero t ∧ z.ops.Agrees i x.val t w.val ∧ p w := by
  obtain ⟨H,keep⟩ := z.model.sep I (fun j => ¬ j = i) (by zf_form)
  let P := z.ops.pair i i
  have single {j} (e : R j P) : j = i := (z.model.pair.mp e).elim id id
  have sub : z.ops.Sub H I := fun _ e => ((keep _).mp e).1
  have diff : z.ops.Diff I H P := by
    intro j
    constructor
    · intro e
      obtain rfl := single e
      exact ⟨hi,fun a => ((keep _).mp a).2 rfl⟩
    · rintro ⟨hj,a⟩
      have eq : j = i := Classical.byContradiction (fun ne => a ((keep _).mpr ⟨hj,ne⟩))
      exact z.model.pair.mpr (.inl eq)
  have sh : z.ops.Sub H z.ops.N := fun _ e => si _ (sub _ e)
  have sp : z.ops.Sub P z.ops.N := fun _ e => si _ (((diff _).mp e).1)
  -- Pull the good complement sections back to the original array space.
  obtain ⟨e,fe,ee⟩ := z.model.take_identity sub
  obtain ⟨_,fg,eg⟩ := z.model.take_map fe z.model.tape
  have outer := z.model.swap_pull sh si fe fg eg (z.ae_split si sub diff cp full)
  -- Transfer the singleton at i to the singleton at zero used by Resample.
  obtain ⟨v,fv,ev⟩ := z.model.const_fun P
    (show R z.ops.zero (z.ops.succ z.ops.zero) from z.model.ord_next)
  have iv : z.ops.Injects v P (z.ops.succ z.ops.zero) :=
    ⟨fv,fun _ _ _ a b => (single (z.model.app_mem fv a).1).trans
      (single (z.model.app_mem fv b).1).symm⟩
  obtain ⟨_,fu,eu⟩ := z.model.take_map iv z.model.tape
  intro k hk
  obtain ⟨O,co,ok⟩ := outer k hk
  refine ⟨O,co,fun x => (ok x).imp_left ?_⟩
  intro good l hl
  obtain ⟨U,cu,hit⟩ := z.model.swap_pull sp z.model.swap_single_sub iv fu eu good l hl
  refine ⟨U,cu,fun r => (hit r).imp_left ?_⟩
  intro fiber
  have fr := z.model.space_iff.mp r.property
  obtain ⟨t,ht,rt,_⟩ := fr.2 _ z.model.ord_next
  obtain ⟨w,fw,agrees,_⟩ := z.model.update_exists (z.model.space_iff.mp x.property) hi ht
  refine ⟨t,⟨w,z.model.space_iff.mpr fw⟩,rt,agrees,fiber _ ?_ ?_⟩
  · intro a ha
    obtain ⟨j,y,hj,_,rfl⟩ := (z.model.space_iff.mp (fg.eval x).property).1 _ ha
    have old := eg _ _ (fg.rep.2 x) j j ((ee j j).mpr ⟨hj,rfl⟩) y
    exact (agrees.2 j ((keep j).mp hj).2 y).mp (old.mp ha)
  · intro a ha
    obtain ⟨j,y,hj,_,rfl⟩ := (z.model.space_iff.mp (fu.eval r).property).1 _ ha
    have ry := (eu _ _ (fu.rep.2 r) _ _ (ev _ hj) y).mp ha
    obtain rfl := single hj
    obtain rfl := z.model.app_unique fr ry rt
    exact agrees.1

end ZFAD
end IU872.ZF
