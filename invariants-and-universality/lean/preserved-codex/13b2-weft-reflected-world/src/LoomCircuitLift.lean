import LoomBorel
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

theorem Circuit.up (h : Circuit V A L R f) (e : Inclusion V E) :
    Circuit E (e.j A) (e.j L) (e.j R) (e.j f) := by
  have c := lift_bound e h.1
  rw [e.natural] at c
  refine ⟨c,lift_map e h.2.1,?_⟩
  intro x y u v w
  obtain ⟨i,a,rfl⟩ := (e.members _ _).mp u
  obtain ⟨j,b,rfl⟩ := (e.members _ _).mp v
  rw [lift_app e h.2.1 a,lift_app e h.2.1 b,e.mem]
  exact h.2.2 _ _ a b ((e.graph _ _ _).mp w)

theorem Settled.up (q : Settled V A L K t A F) (e : Inclusion V E) :
    Settled E (e.j A) (e.j L) (e.j K) (e.j t) (e.j A) (e.j F) := by
  refine ⟨⟨refl _,fun _ _ _ i _ => i⟩,?_⟩
  intro x i
  obtain ⟨z,b,rfl⟩ := (e.members _ _).mp i
  rw [e.mem,q.2 _ b]
  unfold Dark
  apply and_congr <;> apply not_congr
  · constructor
    · rintro ⟨n,a,d⟩
      exact ⟨_,(e.mem _ _).mpr a,(e.graph _ _ _).mpr d⟩
    rintro ⟨n,a,d⟩
    obtain ⟨m,v,rfl⟩ := (e.members _ _).mp a
    exact ⟨m,v,(e.graph _ _ _).mp d⟩
  constructor
  · rintro ⟨n,a,d,l⟩
    exact ⟨_,(e.mem _ _).mpr a,(e.graph _ _ _).mpr d,(e.mem _ _).mpr l⟩
  rintro ⟨n,a,d,l⟩
  obtain ⟨m,v,rfl⟩ := (e.members _ _).mp a
  exact ⟨m,v,(e.graph _ _ _).mp d,(e.mem _ _).mp l⟩

theorem lit_absolute (h : Circuit V A L R f) (e : Inclusion V E) (a : V.mem i A) (K t : V.obj) :
    Lit E (e.j A) (e.j L) (e.j K) (e.j t) (e.j i) ↔ Lit V A L K t i := by
  obtain ⟨F,z,l⟩ := solved h K t
  obtain ⟨H,q,u⟩ := solved (h.up e) (e.j K) (e.j t)
  have b := (e.mem _ _).mpr a
  exact (and_iff_right b).symm.trans ((u _).symm.trans ((together (h.up e) q (z.up e) b b).trans
    ((e.mem _ _).trans ((l _).trans (and_iff_right a)))))

end IU13B2.Dyadic.InternalTree.Loom
