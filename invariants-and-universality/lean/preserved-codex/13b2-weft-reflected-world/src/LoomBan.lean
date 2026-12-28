import LoomReject
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open Fragment
variable {J : V.obj}

theorem broaden (o : Basis V U) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (e : Edges V X Q a L) (m : V.mem (V.ordered s J) Q)
    (n : V.mem (V.ordered t K) Q) (l : V.atPair L (V.ordered s J) (V.ordered t K)) :
    Compare V V.omega (C V) a s J t K := by
  have v : Window V U X := ⟨o,r.points⟩
  have x := (components o.transitive ((w _).mp m).1).1
  have y := (components o.transitive ((w _).mp n).1).1
  obtain ⟨i,j,b⟩ := (edge_pair _ _ _ _ _ _ _ _).mp ((e.2 _ _ m n).mp l)
  refine ⟨i,j,?_⟩
  intro u z
  obtain ⟨_,p,q,h⟩ := b _ z
  exact ⟨_,((r.points _).mp p).2,q,(v.tests x y).mp h⟩

theorem no_reject (o : Basis V U) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (g : FirstMaster V U X P p F f (V.sUnion F))
    (e : Edges V X Q (V.sUnion F) L) (u : V.mem B U) (b : Maximal V Q L B)
    (m : V.mem a F) : ¬Reject V V.omega X Q B a := by
  rintro ⟨fix,s,J,R,h,d⟩
  obtain ⟨_,i,rfl⟩ := d.1
  have v : Window V U X := ⟨o,r.points⟩
  obtain ⟨s₀,j⟩ := components o.transitive ((w _).mp i).1
  have l := o.map j (hands_inside r w i).2 d.2.1
    (fun _ k => o.transitive _ r.space _ (d.2.1.2 _ k).1)
  have y := (v.defeat w ((r.entries _).mp (g.filter.sub _ m)).1 u s₀ j l).mp d
  obtain ⟨q,c,z,z₀,first₀,second₀⟩ := b.2.2 _ i
  obtain ⟨a',I,h₀,rfl⟩ := split_stock W ((w _).mp z₀).2
  obtain ⟨t,K,h₁,rfl⟩ := split_stock W ((w _).mp (b.1 _ c)).2
  have α := broaden o r w e z₀ i first₀
  have β := broaden o r w e z₀ (b.1 _ c) second₀
  have sub := (g.extendsFilter _ m).2.2
  apply y.2.2.2 _ _ _ c rfl
  rcases common_prefix W ((stock_pair W _ _).mp ((w _).mp i).2) h₁ h₀ α.1 β.1 with j|j
  · exact .inr (revert_compare g.master.valid (down h sub) (fun _ k => ⟨_,(y.2.1.2 _ k).2⟩)
      (shorten β.1 j α))
  exact .inl (revert_compare g.master.valid sub (fix _ _ _ c rfl) (shorten α.1 j β))

theorem clear (o : Basis V U) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (g : FirstMaster V U X P p F f (V.sUnion F))
    (e : Edges V X Q (V.sUnion F) L) (u : V.mem B U) (b : Maximal V Q L B)
    (y : RejectCut V U) (q : V.mem Q U) (m : V.mem a F) (l : Fixed V a B) :
    ∃ c, V.mem c F ∧ V.sub a c ∧ ¬ Slice.FailureIn V U V.omega X Q c B := by
  obtain ⟨t,j,k⟩ := meet_question g.filter (y _ _ _ _ r.order r.space q u) (by
    intro x i
    by_cases d : ∃ z, BinaryNames.Below V P z x ∧ Reject V V.omega X Q B z
    · obtain ⟨_,h,v⟩ := d
      exact ⟨_,h,.inl v⟩
    exact ⟨_,⟨i,i,refl _⟩,.inr d⟩)
  have d := k.resolve_left (no_reject o r w g e u b j)
  obtain ⟨c,h,x,z⟩ := lower_pair g.filter m j
  refine ⟨c,h,x.2.2,?_⟩
  intro bad
  obtain ⟨_,i,t⟩ := from_failure o r w x.1 u (fixed_up l x.2.2) bad
  exact d ⟨_,finer i z,t⟩

end IU13B2.Dyadic.InternalTree.Loom
