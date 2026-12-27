import ReadAnyRows824
import CoinForcing824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU11121.Forcing
namespace Brief824.Degree.ReadAny
open Relative
variable {V : ZFCModel.{0}} (h : ZF V.toSets) (z : Relative.choice V.toSets)
variable {G : Set V.obj} {s : V.obj}
variable (g : Generic (coinOrder (V:=V) h z) G)

include h z in
theorem above_positive {p q : V.obj} (a : condition V.toSets p) (b : code V.toSets q)
    (u : aeLe V.toSets (event V.toSets p) (event V.toSets q)) : condition V.toSets q := by
  refine ⟨b,fun n => a.2 (null_sub (null_union h z u n) ?_)⟩
  intro r _ e
  exact (Classical.em (event V.toSets q r)).elim Or.inr (fun l => .inl ⟨e,l⟩)

theorem missed {F : V.obj → Prop} {p c : V.obj} (v : ∀ x, F x → ((coinOrder (V:=V) h z)).valid x)
    (mon : ∀ x y, Refines (coinOrder (V:=V) h z) y x → F x → F y)
    (vp : ((coinOrder (V:=V) h z)).valid p) (u : ∀ x, real V.toSets x → (event V.toSets c x ↔ ¬ event V.toSets p x))
    (miss : Misses (coinOrder (V:=V) h z) F p) :
    ∀ x, F x → aeLe V.toSets (event V.toSets x) (event V.toSets c) := by
  intro x e
  have a : condition V.toSets x := v _ e
  have b : condition V.toSets p := vp
  have n : coinNull V.toSets (fun r => event V.toSets x r ∧ event V.toSets p r) := by
    apply Classical.byContradiction
    intro l
    obtain ⟨t,tx,tp⟩ := refines h a.1 b.1 l
    exact miss t ⟨tp.1,vp,tp.2⟩ (mon x t ⟨tx.1,v _ e,tx.2⟩ e)
  exact null_sub n fun r rr f => ⟨f.1,Classical.byContradiction fun a => f.2 ((u _ rr).mpr a)⟩

include g
/-- The supremum of a ground downward closed set belongs to the generic
exactly when the generic meets that set. -/
theorem seen_iff {F : V.obj → Prop} (v : ∀ x, F x → ((coinOrder (V:=V) h z)).valid x)
    (mon : ∀ x y, Refines (coinOrder (V:=V) h z) y x → F x → F y)
    (d : ∃ p ∈ G, DecidesAt (coinOrder (V:=V) h z) F p) (l : eventSup V F s) :
    Seen G F ↔ s ∈ G := by
  constructor
  · rintro ⟨p,m,b⟩
    have a := l.2.1 _ b
    exact g.weaker p m s ⟨g.valid _ m,above_positive (V:=V) h z (g.valid _ m) l.1 a,a⟩
  intro a
  obtain ⟨p,m,e|miss⟩ := d
  · exact ⟨p,m,e⟩
  have rp : condition V.toSets p := g.valid _ m
  obtain ⟨c,cc,u⟩ := event_not h rp.1
  have upper := l.2.2 c cc (missed h z v mon rp u miss)
  obtain ⟨w,_,p',s'⟩ := g.directed _ m _ a
  exact False.elim ((decision h z rp.1 cc u).2.2.1 w ⟨p'.1,p'.2.2⟩
    ⟨s'.1,ae_trans h z s'.2.2 upper⟩)

omit g in
theorem read_rows {B R : V.obj} (carrier : ∀ p, V.mem p B ↔ ((coinOrder (V:=V) h z)).valid p)
    (mon : ∀ i, nat V.toSets i → ∀ x y, Refines (coinOrder (V:=V) h z) y x → V.atPair R i x → V.atPair R i y) :
    ∃ A, events V.toSets A ∧ ∀ {G : Set V.obj}, Generic (coinOrder (V:=V) h z) G → ∀ i, nat V.toSets i →
      (Seen G (fun x => V.atPair R i x) ↔ V.app A i ∈ G) := by
  have u (p) (b : V.mem p B) : code V.toSets p := (show condition V.toSets p from (carrier _).mp b).1
  obtain ⟨A,a,t⟩ := rows h z u R
  refine ⟨A,a,?_⟩
  intro G g i ni
  obtain ⟨D,d⟩ := V.cut B (push R (V.env i))
    (fun s => V.atPair (s 1) (s 2) (s 0)) (by int16410)
  change ∀ x, V.mem x D ↔ V.mem x B ∧ V.atPair R i x at d
  let F := fun x => V.mem x B ∧ V.atPair R i x
  have e : (fun x => V.mem x D) = F := funext fun x => propext (d x)
  have m := g.ground D
  rw [e] at m
  have k : Seen G (fun x => V.atPair R i x) ↔ Seen G F :=
    ⟨fun ⟨p,v,r⟩ => ⟨p,v,(carrier p).mpr (g.valid _ v),r⟩,fun ⟨p,v,_,r⟩ => ⟨p,v,r⟩⟩
  exact k.trans (seen_iff h z g (fun p b => (carrier p).mp b.1)
    (fun _ _ t a => ⟨(carrier _).mpr t.1,mon i ni _ _ t a.2⟩) m (t i ni))
end Brief824.Degree.ReadAny
