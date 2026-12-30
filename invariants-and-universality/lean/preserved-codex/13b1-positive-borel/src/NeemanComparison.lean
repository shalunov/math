import NeemanCarrier
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000

/-! Compare the selected large collapse with the small record inside
the issuing model. The small stock need not contain every representative
of a predecessor, only one with the same incoming binary tests. -/
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q κ Λ E F T R P G X K U V j σ π I N Y A D Z W B : M.obj}

structure Window (M : ZFCModel.{0}) (T R U K B : M.obj) : Prop where
  sub : M.sub U T
  map : M.Map K U B
  read : ∀ p, M.mem p U → ∀ y, M.mem y (M.app K p) ↔
    ∃ q, M.mem q U ∧ M.atPair R q p ∧ M.app K q = y
  trim : ∀ p q, M.mem p U → M.mem q T → M.atPair R q p →
    ∃ t, M.mem t U ∧ M.atPair R t p ∧
      ∀ u, M.mem u T → (M.atPair R u q ↔ M.atPair R u t)

namespace Carrier
variable (c : Carrier M Q κ Λ E F T R P G)
include c

theorem incoming {p y : M.obj} (pt : M.mem p T) :
    M.mem y (M.app G p) ↔ ∃ q, M.mem q T ∧ M.atPair R q p ∧ M.app G q = y := by
  rw [c.read pt]
  exact exists_congr fun _ => and_congr_right fun qt =>
    and_congr (c.reads.2 _ _ qt pt).symm Iff.rfl

theorem same_value {p t : M.obj} (pt : M.mem p T) (tt : M.mem t T)
    (tests : ∀ u, M.mem u T → (M.atPair R u p ↔ M.atPair R u t)) :
    M.app G p = M.app G t := by
  apply M.laws.ext
  intro y
  rw [c.incoming pt,c.incoming tt]
  exact exists_congr fun _ => and_congr_right fun ut => and_congr (tests _ ut) Iff.rfl

theorem compare (w : Window M T R U K B) :
    ∀ p, M.mem p U → M.app G p = M.app K p := by
  intro p pu
  by_contra bad
  obtain ⟨D,d⟩ := M.cut U (push G (M.env K))
    (fun v => ∃ x y, M.atPair (v 1) (v 0) x ∧ M.atPair (v 2) (v 0) y ∧ x ≠ y) (by sets16410)
  change ∀ p, M.mem p D ↔ M.mem p U ∧ ∃ x y, M.atPair G p x ∧ M.atPair K p y ∧ x ≠ y at d
  have mk t (u : M.mem t U) (v : M.app G t ≠ M.app K t) : M.mem t D :=
    (d _).mpr ⟨u,_,_,(c.map.2 _ (w.sub _ u)).2,(w.map.2 _ u).2,v⟩
  obtain ⟨t,td,l⟩ := c.founded _ (fun _ u => w.sub _ ((d _).mp u).1) ⟨_,mk _ pu bad⟩
  obtain ⟨tu,_,_,a,b,n⟩ := (d _).mp td
  rw [←map_at c.map a,←map_at w.map b] at n
  have step q (qu : M.mem q U) (hit : M.atPair R q t) : M.app G q = M.app K q := by
    by_contra no
    exact l q (mk q qu no) hit
  apply n
  apply M.laws.ext
  intro y
  rw [c.incoming (w.sub _ tu),w.read _ tu]
  constructor
  · rintro ⟨q,qt,r,rfl⟩
    obtain ⟨z,zu,h,k⟩ := w.trim _ _ tu qt r
    exact ⟨z,zu,h,((c.same_value qt (w.sub _ zu) k).trans (step z zu h)).symm⟩
  rintro ⟨q,qu,r,rfl⟩
  exact ⟨q,w.sub _ qu,r,step q qu r⟩

theorem includes (w : Window M T R U K B) (o : M.Onto K U B) : M.sub B P := by
  intro x xb
  obtain ⟨p,pu,rfl⟩ := o _ xb
  rw [←c.compare w p pu]
  exact (c.map.2 _ (w.sub _ pu)).1

/-- The low copy is calculated from the original predecessor/issuer
rule. No equality of the shifted arrow with σ on D is assumed. -/
theorem agree_low (w : Window M T R U (M.app σ I) B)
    (el : Elementary M Y X σ) (ty : M.isTrans Y) (tx : M.isTrans X)
    (iy : M.mem I Y) (small : ∀ x, M.mem x D → ∃ f a, M.mem f Z ∧
      M.mem a W ∧ M.atPair I (M.ordered f a) x)
    (agree : ∀ f, M.mem f Z → M.app π f = M.app σ f)
    (copy : ∀ f a x, M.mem f Z → M.mem a W → M.atPair I (M.ordered f a) x →
      M.atPair G (M.ordered (M.app π f) (M.app σ a)) (M.app j x)) :
    ∀ x, M.mem x D → M.app j x = M.app σ x := by
  intro x xd
  obtain ⟨f,a,fz,aw,v⟩ := small _ xd
  have m := el.atPair ty tx iy v
  have key := IU13B1.Large.Emb.key_mem ty iy v
  rw [el.ordered ty tx key,←agree f fz] at m
  exact (map_at c.map (copy _ _ _ fz aw v)).symm.trans
    ((c.compare w _ (pair_domain w.map m).1).trans (map_at w.map m))

end Carrier
end IU13B1.Neeman
