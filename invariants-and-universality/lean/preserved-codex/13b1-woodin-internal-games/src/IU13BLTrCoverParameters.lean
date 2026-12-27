import IU13BLTraceSurjective
import IU13BLTrCover

/-! A single ground domain for three parameters and a name of the
given extension object. Restriction below is formed as an actual
internal graph, with no choice of new values. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
open IU13B1.SmallNames

theorem cover_parameters {M : ZFCModel.{0}} {Q : IU11121.Forcing.Order M.toSets}
    (L : Presentation Q) {Z : Set M.obj} (z : Generic Q Z)
    {f b : M.obj} {T : (extension L z).obj}
    (m : M.Map f L.carrier b) (inj : M.InjOn f L.carrier) (tf : LabelFilter L z f T)
    (A B C : M.obj) (y : (extension L z).obj) :
    ∃ W, M.isTrans W ∧ M.mem A W ∧ M.mem B W ∧ M.mem C W ∧
      ∃ u, M.mem u W ∧ Emb.Eval.Value (extension L z) T (check L z u) y := by
  obtain ⟨u,v⟩ := label_surjective L z m inj tf y
  obtain ⟨W,t,h⟩ := IU16410.CohenRealization.ground_transitive_cover M
    (M.pair (M.pair A B) (M.pair C u))
  have ab := t _ h (M.pair A B) ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  have cu := t _ h (M.pair C u) ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact ⟨W,t,t _ ab _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),
    t _ ab _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl)),
    t _ cu _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),u,
    t _ cu _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl)),v⟩

universe u
variable {M : ZFCModel.{u}} {X N W A B j J Z Y V : M.obj}

theorem image_cover (e : Elementary M X N j) (tx : M.isTrans X)
    (tn : M.isTrans N) (_tw : M.isTrans W) (mw : M.mem W X)
    (sub : M.sub A W) (ma : M.mem A W) (_bn : M.sub B N)
    (s : M.sub B (M.app j A)) : M.sub B (M.app j W) :=
  fun x hx => (e.sub_iff tx tn (tx _ mw _ ma) mw).mpr sub x (s x hx)

theorem restrict_map (m : M.Map J X Z) (inj : M.InjOn J X) (sub : M.sub Y X)
    (bound : ∀ x, M.mem x Y → M.mem (M.app J x) V) :
    ∃ j, M.Map j Y V ∧ M.InjOn j Y ∧ ∀ x, M.mem x Y → M.app j x = M.app J x := by
  obtain ⟨k,t⟩ := M.relate Y V (M.env J)
    (fun s => M.atPair (s 2) (s 0) (s 1)) (by int16410)
  change M.Rel Y V k (M.atPair J) at t
  obtain ⟨mk,l⟩ := t.map (fun x hx =>
    ⟨_,bound x hx,(m.2 _ (sub x hx)).2,fun _ _ p => (map_at m p).symm⟩)
  have eq (x) (hx : M.mem x Y) : M.app k x = M.app J x := (map_at m (l x hx)).symm
  exact ⟨k,mk,fun x y hx hy h => inj x y (sub x hx) (sub y hy)
    ((eq x hx).symm.trans (h.trans (eq y hy))),eq⟩

end IU13B1.Large.Lift
