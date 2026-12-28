import LoomGuard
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

theorem all_small {P₀ : V.obj → V.obj → Prop} (c : Count V A)
    (h : V.Rel A (C V) R P₀) (b : ∀ a, V.mem a A → Event V (P₀ a)) :
    Event V (fun x => ∀ a, V.mem a A → P₀ a x) := by
  by_cases n : ∃ a, V.mem a A
  · obtain ⟨F,m,s⟩ := onto_of_small c n
    obtain ⟨L,l⟩ := V.relate V.omega (C V) (push F (V.env R))
      (fun z => ∃ a, V.atPair (z 2) (z 0) a ∧ V.atPair (z 3) a (z 1)) (by int16410)
    have w : V.Rel V.omega (C V) L (fun i x => P₀ (V.app F i) x) := by
      refine ⟨l.1,fun i x a t => (l.2 _ _ a t).trans ?_⟩
      have u := m.2 _ a
      exact ⟨fun ⟨_,g,k⟩ => (h.2 _ _ u.1 t).mp ((map_at m g).symm ▸ k),
        fun z => ⟨_,u.2,(h.2 _ _ u.1 t).mpr z⟩⟩
    refine (event_all w (fun _ a => b _ (m.2 _ a).1)).agree ?_
    intro t _
    refine ⟨?_,fun z _ a => z _ (m.2 _ a).1⟩
    intro k x i
    obtain ⟨_,a,rfl⟩ := s _ i
    exact k _ a
  exact (constant_event V True).agree fun _ _ =>
    ⟨fun _ x i => (n ⟨x,i⟩).elim,fun _ => trivial⟩

def Probe (V : ZFCModel.{0}) (o c f p s H t : V.obj) :=
  (∀ n, V.mem n o → (∃ z, V.mem z s ∧ V.atPair f z n) → V.mem n t) ∧
    ∀ x y, V.atPair p x y → Pass V o c f s H x y t

theorem probe_def (V : ZFCModel.{0}) (o c f p s H t : Nat) :
    V.D (fun a => Probe V (a o) (a c) (a f) (a p) (a s) (a H) (a t)) := by
  unfold Probe
  repeat first | apply pass_def | apply D.atom | apply D.atPair | apply D.both |
    apply D.imp | apply D.some | apply D.every

theorem probe_event (c : Count V A) (m : V.Map p A X) (f s H : V.obj) :
    Event V (Probe V V.omega (C V) f p s H) := by
  obtain ⟨_,u⟩ := V.relate V.omega (C V) (push s (V.env f))
    (fun z => (∃ v, V.mem v (z 2) ∧ V.atPair (z 3) v (z 0)) → V.mem (z 0) (z 1)) (by int16410)
  change V.Rel V.omega (C V) _ (fun i t =>
    (∃ v, V.mem v s ∧ V.atPair f v i) → V.mem i t) at u
  apply (event_all u (fun _ _ => (constant_event V _).imp (bit_event V _))).both
  obtain ⟨_,w⟩ := V.relate A (C V) (push V.omega (push (C V) (push f (push p (push s (V.env H))))))
    (fun z => ∀ y, V.atPair (z 5) (z 0) y →
      Pass V (z 2) (z 3) (z 4) (z 6) (z 7) (z 0) y (z 1))
    (by repeat first | apply pass_def | apply D.atPair | apply D.imp | apply D.every)
  change V.Rel A (C V) _ (fun x t => ∀ y, V.atPair p x y → Pass V V.omega (C V) f s H x y t) at w
  refine (all_small c w ?_).agree ?_
  · intro x i
    exact (pass_event V f s H x (V.app p x)).agree fun _ _ =>
      ⟨fun l _ v => map_at m v ▸ l,fun l => l _ (m.2 _ i).2⟩
  intro t _
  refine ⟨?_,fun l x _ => l x⟩
  intro k x y a
  obtain ⟨z,h,w⟩ := m.1 _ a
  exact k _ ((ordered_inj (M := V) w).1.symm ▸ h) _ a

end IU13B2.Dyadic.InternalTree.Loom
