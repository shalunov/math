import IU13BEmbLabels
import IU13BEmbEvalTotal
import IUBankReadout

/-! Interpret a ground check-name certificate in a transitive extension.
The inclusion only controls old sets. The set of active labels may be new. -/
namespace IU13B1.Large.Emb.Eval
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU11121.Extension
variable {M E : ZFCModel.{0}} {D T x u : M.obj} {L : E.obj}

theorem old_edge (i : Inclusion M E) {z w : E.obj} (p : E.atPair (i.j T) z w) :
    ∃ a b, M.atPair T a b ∧ i.j a = z ∧ i.j b = w := by
  obtain ⟨t,_,q⟩ := (i.members _ _).mp p
  have h : E.mem (E.pair z w) (i.j t) := by
    rw [q]
    exact (E.laws.pair_spec _ _ _).mpr (.inr rfl)
  obtain ⟨f,_,r⟩ := (i.members _ _).mp h
  have hz : E.mem z (i.j f) := by
    rw [r]
    exact (E.laws.pair_spec _ _ _).mpr (.inl rfl)
  have hw : E.mem w (i.j f) := by
    rw [r]
    exact (E.laws.pair_spec _ _ _).mpr (.inr rfl)
  obtain ⟨a,_,rfl⟩ := (i.members _ _).mp hz
  obtain ⟨b,_,rfl⟩ := (i.members _ _).mp hw
  exact ⟨a,b,(i.graph _ _ _).mp p,rfl,rfl⟩

theorem labels_inclusion (i : Inclusion M E) (l : Labels M D T) :
    Labels E (i.j D) (i.j T) := by
  intro z w p
  obtain ⟨a,b,q,rfl,rfl⟩ := old_edge i p
  constructor
  · intro y m
    obtain ⟨c,ca,rfl⟩ := (i.members _ _).mp m
    obtain ⟨v,t,h⟩ := (l _ _ q).1 c ca
    refine ⟨_,(i.graph _ _ _).mpr t,fun p pd => ?_⟩
    obtain ⟨s,sd,rfl⟩ := (i.members _ _).mp pd
    exact (i.graph _ _ _).mpr (h s sd)
  · intro v p k
    obtain ⟨c,s,r,rfl,rfl⟩ := old_edge i k
    obtain ⟨y,ya,t⟩ := (l _ _ q).2 c s r
    exact ⟨_,(i.mem _ _).mpr ya,(i.graph _ _ _).mpr t⟩

theorem checked_inclusion (i : Inclusion M E) (c : Checked M D x u) :
    Checked E (i.j D) (i.j x) (i.j u) := by
  obtain ⟨T,l,t⟩ := c
  exact ⟨_,labels_inclusion i l,(i.graph _ _ _).mpr t⟩

theorem reverse_graph (M : ZFCModel.{0}) (T : M.obj) :
    ∃ F, ∀ a b, M.atPair F a b ↔ M.atPair T b a := by
  let Z := M.sUnion (M.sUnion T)
  obtain ⟨F,f⟩ := M.relate Z Z (M.env T)
    (fun s => M.atPair (s 2) (s 1) (s 0)) (by int16410)
  change M.Rel Z Z F (fun a b => M.atPair T b a) at f
  refine ⟨F,fun a b => ?_⟩
  constructor
  · intro e
    obtain ⟨x,y,hx,hy,r⟩ := f.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) r
    exact (f.2 _ _ hx hy).mp e
  · intro e
    have mb : M.mem b Z :=
      (M.laws.union_spec _ _).mpr ⟨M.pair b a,(M.laws.union_spec _ _).mpr
        ⟨M.ordered b a,e,(M.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,
        (M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
    exact (f.2 _ _ (second e) mb).mpr e

theorem value_of_checked {K : M.obj} (c : Checked M D x u)
    (nonempty : ∃ p, M.mem p K ∧ M.mem p D) : Value M K u x := by
  obtain ⟨p,pk,pd⟩ := nonempty
  obtain ⟨T,l,t⟩ := c
  obtain ⟨F,f⟩ := reverse_graph M T
  refine ⟨F,?_,(f _ _).mpr t⟩
  intro a z e
  have step := l _ _ ((f _ _).mp e)
  constructor
  · rintro b ⟨q,_,h⟩
    obtain ⟨y,m,k⟩ := step.2 _ _ h
    exact ⟨_,(f _ _).mpr k,m⟩
  · intro y m
    obtain ⟨v,k,g⟩ := step.1 _ m
    exact ⟨_,⟨_,pk,g p pd⟩,(f _ _).mpr k⟩

theorem checked_value (i : Inclusion M E) (c : Checked M D x u)
    (sub : E.sub L (i.j D)) (ne : ∃ p, E.mem p L) : Value E L (i.j u) (i.j x) := by
  obtain ⟨p,hp⟩ := ne
  exact value_of_checked (checked_inclusion i c) ⟨p,hp,sub _ hp⟩

theorem checked_val (i : Inclusion M E) (c : Checked M D x u)
    (sub : E.sub L (i.j D)) (ne : ∃ p, E.mem p L) : E.Val L (i.j u) (i.j x) := by
  obtain ⟨Z,t,m⟩ := IU16410.CohenRealization.ground_transitive_cover E (i.j u)
  exact (val_iff t m).mpr (checked_value i c sub ne)

end IU13B1.Large.Emb.Eval
