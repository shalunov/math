import SharpMarkedZF
import ShuttleMarked
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25500000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.Cross
variable {V : ZFCModel.{0}}

theorem sharp_marked_tape_unique {a X R β f B T g x T' g' x' : V.obj}
    (first : Marked V a X R β f B T g x) (second : Marked V a X R β f B T' g' x') :
    x = x' ∧ T = T' ∧ g = g' := by
  let diff (v : V.obj) := ∃ i, V.mem i a ∧ V.atPair g i v ∧
    ∃ w, V.atPair g' i w ∧ v ≠ w
  obtain ⟨F,rF⟩ := V.cut T (push a (push g (V.env g')))
    (fun s => ∃ i, V.mem i (s 1) ∧ V.atPair (s 2) i (s 0) ∧
      ∃ w, V.atPair (s 3) i w ∧ s 0 ≠ w)
    (D.some ((D.atom V 0 2).both ((D.atPair V 3 0 1).both
      (D.some ((D.atPair V 5 1 0).both ((D.equal V 2 0).neg))))))
  change ∀ v, V.mem v F ↔ V.mem v T ∧ diff v at rF
  have agree (i : V.obj) (ia : V.mem i a) : V.app g i = V.app g' i := by
    by_contra neq
    have bad := (rF _).mpr ⟨(first.map.2 _ ia).1,_,ia,(first.map.2 _ ia).2,
      _,(second.map.2 _ ia).2,neq⟩
    obtain ⟨v,vF,least⟩ := V.laws.foundation F (nonempty_set bad)
    obtain ⟨vT,j,ja,jg,w,jg',ne⟩ := (rF v).mp vF
    have eg := map_at first.map jg
    have eh := map_at second.map jg'
    have localAgree (k : V.obj) (ka : V.mem k a) (kv : V.mem (V.app g k) v) :
        V.app g k = V.app g' k := Classical.byContradiction fun h =>
      least _ kv ((rF _).mpr ⟨(first.map.2 _ ka).1,k,ka,(first.map.2 _ ka).2,
        _,(second.map.2 _ ka).2,h⟩)
    have edges (k : V.obj) (ka : V.mem k a) (e : k ≠ j) :
        V.mem (V.app g k) v ↔ V.mem (V.app g' k) w := by
      rw [←eg,←eh]
      have b₁ := first.bit _ _ ka ja
      have b₂ := second.bit _ _ ka ja
      exact ⟨fun h => ((b₂.mp (b₁.mpr (.inl h))).elim id (fun h => (e h.1).elim)),
        fun h => ((b₁.mp (b₂.mpr (.inl h))).elim id (fun h => (e h.1).elim))⟩
    apply ne
    apply V.laws.ext
    intro z
    constructor
    · intro zv
      obtain ⟨k,ka,ek⟩ := first.total _ (first.trans _ vT _ zv)
      have nd : k ≠ j := by
        intro eq
        have h := (eq ▸ ek).symm.trans eg
        exact not_self (h ▸ zv)
      have zv' : V.mem (V.app g k) v := ek.symm ▸ zv
      have eq := localAgree k ka zv'
      exact (eq.symm.trans ek) ▸ ((edges _ ka nd).mp zv')
    · intro zw
      have wT' : V.mem w T' := eh ▸ (second.map.2 _ ja).1
      obtain ⟨k,ka,ek⟩ := second.total _ (second.trans _ wT' _ zw)
      have nd : k ≠ j := by
        intro eq
        have h := (eq ▸ ek).symm.trans eh
        exact not_self (h ▸ zw)
      have w' : V.mem (V.app g' k) w := ek.symm ▸ zw
      have vv := (edges _ ka nd).mpr w'
      exact ((localAgree k ka vv).trans ek) ▸ vv
  have roots : x = x' := by
    obtain ⟨i,ia,e⟩ := first.total _ first.root
    have b := (first.bit _ _ ia ia).mpr (.inr ⟨rfl,e⟩)
    have ei := (agree _ ia).symm.trans e
    exact ei.symm.trans (((second.bit _ _ ia ia).mp b).elim
      (fun bad => (not_self bad).elim) And.right)
  have domains : T = T' := V.laws.ext _ _ fun y => by
    constructor
    · intro h
      obtain ⟨i,ia,e⟩ := first.total _ h
      exact ((agree _ ia).symm.trans e) ▸ (second.map.2 _ ia).1
    · intro h
      obtain ⟨i,ia,e⟩ := second.total _ h
      exact ((agree _ ia).trans e) ▸ (first.map.2 _ ia).1
  have maps : g = g' := V.laws.ext _ _ fun z => by
    constructor
    · intro h
      obtain ⟨i,ia,e⟩ := first.map.1 _ h
      exact ((e.trans (congrArg (V.ordered i) (agree _ ia))).symm) ▸ (second.map.2 _ ia).2
    · intro h
      obtain ⟨i,ia,e⟩ := second.map.1 _ h
      exact ((e.trans (congrArg (V.ordered i) (agree _ ia).symm)).symm) ▸ (first.map.2 _ ia).2
  exact ⟨roots,domains,maps⟩

end IU13B2.Dyadic.InternalTree.Loom
