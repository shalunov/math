import LoomInverse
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

theorem pull_algebra (m : BorelMap V f) (h : SigmaC V S) :
    ∃ R, SigmaC V R ∧ ∀ A, V.mem A R ↔ V.sub A (C V) ∧ Accepts V (C V) f S A := by
  obtain ⟨R,r⟩ := V.cut (V.power (C V)) (push (C V) (push f (V.env S)))
    (fun s => Accepts V (s 1) (s 2) (s 3) (s 0)) (by unfold Accepts Pulls; int16410)
  have w (A) : V.mem A R ↔ V.sub A (C V) ∧ Accepts V (C V) f S A :=
    (r _).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  refine ⟨R,⟨fun _ p => ((r _).mp p).1,?_,?_,?_,?_⟩,w⟩
  · intro A a
    obtain ⟨B,b,d⟩ := m.2 _ a
    exact (w _).mpr ⟨a.1,B,b.2 _ h,(pulls_iff m.1).mpr
      (fun _ => ⟨fun i => ⟨b.1 _ i,(d _ (b.1 _ i)).mp i⟩,fun i => (d _ i.1).mpr i.2⟩)⟩
  · intro A D a t
    obtain ⟨_,B,b,p⟩ := (w _).mp a
    obtain ⟨Y,y⟩ := inverse V (C V) f D
    refine (w _).mpr ⟨fun _ j => ((t _).mp j).1,Y,h.2.2.1 _ _ b ?_,y⟩
    intro x
    rw [(pulls_iff m.1).mp y,t,(pulls_iff m.1).mp p]
    exact and_congr_right fun a₀ => by rw [and_iff_right (m.1.2 _ a₀).1,and_iff_right a₀]
  · intro A D U a d t
    obtain ⟨z,B,b,p⟩ := (w _).mp a
    obtain ⟨_,X,i,l⟩ := (w _).mp d
    obtain ⟨Y,y⟩ := inverse V (C V) f U
    refine (w _).mpr ⟨fun _ j => z _ ((t _).mp j).1,Y,h.2.2.2.1 _ _ _ b i ?_,y⟩
    intro x
    rw [(pulls_iff m.1).mp y,t,(pulls_iff m.1).mp p,(pulls_iff m.1).mp l]
    exact ⟨fun a => ⟨⟨a.1,a.2.1⟩,a.1,a.2.2⟩,fun a => ⟨a.1.1,a.1.2,a.2.2⟩⟩
  intro F U a t
  refine (w _).mpr ⟨?_,inverse_union m.1 h a.1 (fun _ u => ((w _).mp (a.2 _ u)).2) t⟩
  intro x b
  obtain ⟨_,i,j⟩ := (t _).mp b
  exact ((w _).mp (a.2 _ i)).1 _ j

theorem pull_event {P₀ : V.obj → Prop} (m : BorelMap V f) (p : Event V P₀) :
    Event V (fun t => P₀ (V.app f t)) := by
  obtain ⟨A,a,i⟩ := p
  obtain ⟨B,b⟩ := inverse V (C V) f A
  have e := (pulls_iff m.1).mp b
  refine ⟨B,⟨fun _ x => ((e _).mp x).1,?_⟩,
    fun _ x => (e _).trans ((and_iff_right x).trans (i _ (m.1.2 _ x).1))⟩
  intro S h
  obtain ⟨_,s,l⟩ := pull_algebra m h
  obtain ⟨_,U,u,d⟩ := (l _).mp (a.2 _ s)
  have eq : U = B := V.laws.ext _ _ (fun _ => ((pulls_iff m.1).mp d _).trans (e _).symm)
  exact eq ▸ u

theorem compose (m : BorelMap V f) (u : BorelMap V g) :
    ∃ h, BorelMap V h ∧ ∀ t, V.mem t (C V) → V.app h t = V.app g (V.app f t) := by
  obtain ⟨_,w⟩ := V.relate (C V) (C V) (push f (V.env g))
    (fun s => ∃ a, V.atPair (s 2) (s 0) a ∧ V.atPair (s 3) a (s 1)) (by int16410)
  change V.Rel (C V) (C V) _ (fun t y => ∃ a, V.atPair f t a ∧ V.atPair g a y) at w
  obtain ⟨h,l,d⟩ := select w (fun _ i => by
    have k := m.1.2 _ i
    have j := u.1.2 _ k.1
    exact ⟨_,j.1,_,k.2,j.2⟩)
  have b (x) (i : V.mem x (C V)) : V.app h x = V.app g (V.app f x) := by
    obtain ⟨_,p,q⟩ := d _ i
    rw [map_at m.1 p,map_at u.1 q]
  exact ⟨h,⟨l,fun A a => (pull_event m (u.2 _ a)).agree fun _ i => by rw [b _ i]⟩,b⟩

end IU13B2.Dyadic.InternalTree.Loom
