import WeftStructures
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

open IU13B1.Large
variable {δ α κ η ρ : V.obj}

theorem iso_minus (e : Inclusion V E) (t : Function.Surjective e.j) (U D Y : V.obj) :
    minus E (e.j U) (e.j D) (e.j Y) ↔ minus V U D Y := by
  refine iso_forall t fun s => ?_
  simp only [e.mem]

theorem iso_meet (e : Inclusion V E) (t : Function.Surjective e.j) (D B Y : V.obj) :
    IU13B1.Large.meet E (e.j D) (e.j B) (e.j Y) ↔ IU13B1.Large.meet V D B Y := by
  refine iso_forall t fun s => ?_
  simp only [e.mem]

theorem iso_project (e : Inclusion V E) (t : Function.Surjective e.j) (n X D i Y : V.obj) :
    IU13B1.Large.project E (e.j n) (e.j X) (e.j D) (e.j i) (e.j Y) ↔
      IU13B1.Large.project V n X D i Y := by
  refine iso_forall t fun s => ?_
  rw [e.mem]
  refine iff_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨z,h,k⟩
    obtain ⟨u,rfl⟩ := t z
    exact ⟨u,(e.mem _ _).mp h,(iso_column e t _ _ _ _ _).mp k⟩
  rintro ⟨z,h,k⟩
  exact ⟨_,(e.mem _ _).mpr h,(iso_column e t _ _ _ _ _).mpr k⟩

theorem iso_closed (e : Inclusion V E) (t : Function.Surjective e.j)
    (u : codes V n X U) (w : codes V n Y B) (c : IU13B1.Large.Closed V n X Y U B H) :
    IU13B1.Large.Closed E (e.j n) (e.j X) (e.j Y) (e.j U) (e.j B) (e.j H) := by
  constructor
  · intro i j i₀ j₀ d f z
    obtain ⟨x,a,rfl⟩ := (e.members _ _).mp i₀
    obtain ⟨y,b,rfl⟩ := (e.members _ _).mp j₀
    obtain ⟨d,rfl⟩ := t d
    obtain ⟨f,rfl⟩ := t f
    rw [iso_atom e t u _ _ _ a b,iso_atom e t w _ _ _ a b,
        iso_atom e t u _ _ _ a b,iso_atom e t w _ _ _ a b] at z
    exact (e.graph _ _ _).mpr (c.atoms _ _ a b _ _ z)
  · intro d f r p q k l
    obtain ⟨d,rfl⟩ := t d
    obtain ⟨f,rfl⟩ := t f
    obtain ⟨p,rfl⟩ := t p
    obtain ⟨q,rfl⟩ := t q
    exact (e.graph _ _ _).mpr (c.neg _ _ ((e.graph _ _ _).mp r) _ _
      ((iso_minus e t _ _ _).mp k) ((iso_minus e t _ _ _).mp l))
  · intro d f p q r s a b k l
    obtain ⟨d,rfl⟩ := t d
    obtain ⟨f,rfl⟩ := t f
    obtain ⟨p,rfl⟩ := t p
    obtain ⟨q,rfl⟩ := t q
    obtain ⟨a,rfl⟩ := t a
    obtain ⟨b,rfl⟩ := t b
    exact (e.graph _ _ _).mpr (c.conj _ _ _ _ ((e.graph _ _ _).mp r) ((e.graph _ _ _).mp s) _ _
      ((iso_meet e t _ _ _).mp k) ((iso_meet e t _ _ _).mp l))
  intro i i₀ d f r p q k l
  obtain ⟨x,a,rfl⟩ := (e.members _ _).mp i₀
  obtain ⟨d,rfl⟩ := t d
  obtain ⟨f,rfl⟩ := t f
  obtain ⟨p,rfl⟩ := t p
  obtain ⟨q,rfl⟩ := t q
  exact (e.graph _ _ _).mpr (c.some _ a _ _ ((e.graph _ _ _).mp r) _ _
    ((iso_project e t _ _ _ _ _).mp k) ((iso_project e t _ _ _ _ _).mp l))

end IU13B2.Dyadic.InternalTree.Loom
