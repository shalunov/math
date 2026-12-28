import SharpTermGoodLaws
import IU11121Choice
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {S : Set V.obj}

/-- An internally ranked transitive bank of original names gives an
actual old ordinal bound for every ordinal they evaluate to. The
least counterexample set is formed in the genuine extension, so no
metatheoretic Foundation on either model is used. -/
theorem sharp_original_ordinal_name_bound (M : Presentation O) (g : Generic O S)
    {T k r τ : V.obj} (tr : V.isTrans T) (tk : V.mem τ T)
    (ok : V.Ordinal k) (rank : V.Map r T k)
    (lower : ∀ b a, V.mem a T → V.mem b a → V.mem (V.app r b) (V.app r a))
    (ord : (extension M g).Ordinal (g.name τ)) :
    (extension M g).sub (g.name τ) (check M g (V.app r τ)) := by
  let E := extension M g
  let j := check M g
  obtain ⟨q,hq⟩ := actual_label_graph M g T
  change ∀ x y, E.atPair q x y ↔ ∃ u, V.mem u T ∧ j u = x ∧ g.name u = y at hq
  let bad (ρ : E.obj) := ∃ a x, E.atPair q a x ∧ E.atPair (j r) a ρ ∧ E.Ordinal x ∧ ¬ E.sub x ρ
  obtain ⟨B,hB⟩ := E.cut (j k) (push q (E.env (j r)))
    (fun w => ∃ a x, E.atPair (w 1) a x ∧ E.atPair (w 2) a (w 0) ∧
      E.Ordinal x ∧ ¬ E.sub x (w 0))
    (by
      unfold Sets.Ordinal Sets.isTrans Sets.sub
      int16410)
  change ∀ a, E.mem a B ↔ E.mem a (j k) ∧ bad a at hB
  have hit (a : V.obj) (ha : V.mem a T) (oa : E.Ordinal (g.name a))
      (fail : ¬ E.sub (g.name a) (j (V.app r a))) : E.mem (j (V.app r a)) B :=
    (hB _).mpr ⟨(sharp_ground_membership M g _ _).mpr (rank.2 _ ha).1,
      j a,g.name a,(hq _ _).mpr ⟨a,ha,rfl,rfl⟩,
      (old_edge M g _ _ _).mpr (rank.2 _ ha).2,oa,fail⟩
  apply Classical.byContradiction
  intro hp
  obtain ⟨z,hz,min⟩ := E.laws.foundation B (nonempty_set (hit τ tk ord hp))
  obtain ⟨_,a,x,qa,ra,ox,fail⟩ := (hB z).mp hz
  obtain ⟨a₀,ta,rfl,rfl⟩ := (hq a x).mp qa
  obtain ⟨z₀,ar,rfl⟩ := sharp_old_edge_target M g r a₀ z ra
  have eq := (map_at rank ar).symm
  subst z₀
  apply fail
  intro y hy
  obtain ⟨b,p,_,name,eq⟩ := (g.members y a₀).mp hy
  have hpair₀ := (V.laws.pair_spec (V.singleton b) (V.pair b p) _).mpr (.inr rfl)
  have hpair : V.mem (V.pair b p) T := tr _ (tr _ ta _ name) _ hpair₀
  have hbT : V.mem b T := tr _ hpair _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  -- The datum named by the child is an ordinal. Its actual lower name
  -- rank can therefore not be a counterexample in the internal bad set.
  have ordY : E.Ordinal y := ord_mem ox hy
  have hpM : V.mem (V.pair b p) (V.ordered b p) := hpair₀
  have hbP : V.mem b (V.pair b p) := (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  have o₀ := ord_mem ok (rank.2 _ ta).1
  have o₁ := ord_mem ok (rank.2 _ (tr _ ta _ name)).1
  have hL₀ := o₀.1 _ (lower _ _ ta name) _
    (o₁.1 _ (lower _ _ (tr _ ta _ name) hpM) _ (lower _ _ hpair hbP))
  have hL : E.mem (j (V.app r b)) (j (V.app r a₀)) :=
    (sharp_ground_membership M g _ _).mpr hL₀
  have pass : E.sub y (j (V.app r b)) := by
    apply Classical.byContradiction
    intro badY
    exact min _ hL (hit b hbT (eq.symm ▸ ordY) (eq.symm ▸ badY))
  have okr : E.Ordinal (j (V.app r a₀)) :=
    sharp_checked_ordinal M g (ord_mem ok (rank.2 _ ta).1)
  have okb : E.Ordinal (j (V.app r b)) :=
    sharp_checked_ordinal M g (ord_mem ok (rank.2 _ hbT).1)
  rcases ord_compare ordY okb with e|e
  · have identical : j (V.app r b) = y := E.laws.ext _ _ fun i => ⟨e i,pass i⟩
    exact identical ▸ hL
  · exact okr.1 _ hL _ e

end IU13B2.Dyadic.InternalTree.Loom
