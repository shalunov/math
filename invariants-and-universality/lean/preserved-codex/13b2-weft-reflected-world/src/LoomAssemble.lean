import LoomSigma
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

theorem values_unique (b : Values V V.omega T i a F r) (c : Values V V.omega T i a F s) :
    r = s := by
  apply V.laws.ext
  intro n
  exact ⟨fun l => (c.2 _ (b.1 _ l)).mpr ((b.2 _ (b.1 _ l)).mp l),
    fun l => (b.2 _ (c.1 _ l)).mpr ((c.2 _ (c.1 _ l)).mp l)⟩

theorem column_unique (b : Column V V.omega π t a r) (c : Column V V.omega π t a s) :
    r = s := by
  apply V.laws.ext
  intro n
  exact ⟨fun l => (c.2 _ (b.1 _ l)).mpr ((b.2 _ (b.1 _ l)).mp l),
    fun l => (b.2 _ (c.1 _ l)).mpr ((c.2 _ (c.1 _ l)).mp l)⟩

theorem assemble (m : V.Map f (C V) (C V)) (T i a : V.obj) :
    ∃ g, V.Map g (C V) (C V) ∧ ∀ t, V.mem t (C V) →
      Values V V.omega T i a (V.app f t) (V.app g t) := by
  obtain ⟨_,u⟩ := V.relate (C V) (C V) (push V.omega (push T (push i (push a (V.env f)))))
    (fun z => ∃ F, V.atPair (z 6) (z 0) F ∧ Values V (z 2) (z 3) (z 4) (z 5) F (z 1))
    (by unfold Values Wire; int16410)
  change V.Rel (C V) (C V) _ (fun t r => ∃ F, V.atPair f t F ∧ Values V V.omega T i a F r) at u
  obtain ⟨g,l,d⟩ := select u (fun t y => by
    obtain ⟨r,k⟩ := V.cut V.omega (push T (push i (push a (V.env (V.app f t)))))
      (fun z => ∃ j, V.mem j (z 4) ∧ Wire V (z 1) (z 2) (z 3) (z 0) j) (by unfold Wire; int16410)
    have p : V.sub r V.omega := fun _ m => ((k _).mp m).1
    exact ⟨_,(V.laws.power_spec _ _).mpr p,_,(m.2 _ y).2,p,fun _ j => (k _).trans (and_iff_right j)⟩)
  refine ⟨g,l,fun _ h => ?_⟩
  obtain ⟨_,p,w⟩ := d _ h
  exact (map_at m p).symm ▸ w

theorem channel_event (m : V.Map f (C V) (C V)) (T i a n : V.obj)
    (b : ∀ j, V.mem j V.omega → Wire V T i a n j → Event V (fun t => V.mem j (V.app f t))) :
    Event V (fun t => ∃ j, V.mem j (V.app f t) ∧ Wire V T i a n j) := by
  obtain ⟨_,d⟩ := V.relate V.omega (C V) (push T (push i (push a (push n (V.env f)))))
    (fun z => Playing V (z 6) (z 0) (z 1) ∧ Wire V (z 2) (z 3) (z 4) (z 5) (z 0))
    (by unfold Playing Wire; int16410)
  change V.Rel V.omega (C V) _ (fun j t => Playing V f j t ∧ Wire V T i a n j) at d
  have q (j) (t) (h : V.mem t (C V)) : Playing V f j t ↔ V.mem j (V.app f t) :=
    ⟨fun ⟨_,a,v⟩ => (map_at m a).symm ▸ v,fun v => ⟨_,(m.2 _ h).2,v⟩⟩
  have l (j) (k : V.mem j V.omega) : Event V (fun t => Playing V f j t ∧ Wire V T i a n j) := by
    by_cases p : Wire V T i a n j
    · exact (b _ k p).agree fun t m => ((q j _ m).symm.trans (and_iff_left p).symm)
    exact (constant_event V False).agree fun _ _ => ⟨False.elim,fun v => p v.2⟩
  apply (event_some d l).agree
  intro t y
  exact ⟨fun ⟨j,_,v,h⟩ => ⟨j,(q _ _ y).mp v,h⟩,fun ⟨j,v,h⟩ =>
    ⟨j,(V.laws.power_spec _ _).mp (m.2 _ y).1 _ v,(q _ _ y).mpr v,h⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
