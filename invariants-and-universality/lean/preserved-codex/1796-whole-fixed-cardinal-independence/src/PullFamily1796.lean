import StrictRanges1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {A B C f j : M.obj}

theorem precompose (u : M.Map j A B) (v : M.Map f B C) :
    ∃ g, M.Map g A C ∧ ∀ x, M.mem x A → M.app g x = M.app f (M.app j x) := by
  obtain ⟨r,h⟩ := M.relate A C (push f (M.env j))
    (fun s => ∃ b, M.atPair (s 3) (s 0) b ∧ M.atPair (s 2) b (s 1)) (by sets16410)
  change M.Rel A C r (fun x y => ∃ b, M.atPair j x b ∧ M.atPair f b y) at h
  obtain ⟨g,k,e⟩ := ZFCModel.select h (fun _ hx =>
    ⟨_,(v.2 _ (u.2 _ hx).1).1,_,(u.2 _ hx).2,(v.2 _ (u.2 _ hx).1).2⟩)
  refine ⟨g,k,?_⟩
  intro x hx
  obtain ⟨b,z,w⟩ := e _ hx
  rw [map_at u z,map_at v w]

theorem extend_injection {c : M.obj} (u : M.Map j A B) (i : M.InjOn j A)
    (v : M.Map f A C) (hc : M.mem c C) :
    ∃ g, M.Map g B C ∧ ∀ x, M.mem x A → M.app g (M.app j x) = M.app f x := by
  obtain ⟨r,h⟩ := M.relate B C (push f (M.env j))
    (fun s => ∀ a, M.atPair (s 3) a (s 0) → M.atPair (s 2) a (s 1)) (by sets16410)
  change M.Rel B C r (fun x y => ∀ a, M.atPair j a x → M.atPair f a y) at h
  obtain ⟨g,k,e⟩ := ZFCModel.select h (fun x _ => by
    by_cases p : ∃ a, M.atPair j a x
    · obtain ⟨a,ha⟩ := p
      have w := (v.2 _ (pair_domain u ha).1)
      refine ⟨_,w.1,?_⟩
      intro b hb
      have m := i _ _ (pair_domain u ha).1 (pair_domain u hb).1
        ((map_at u ha).trans (map_at u hb).symm)
      exact m ▸ w.2
    exact ⟨c,hc,fun _ t => (p ⟨_,t⟩).elim⟩)
  exact ⟨g,k,fun x hx => (map_at v (e _ (u.2 _ hx).1 x (u.2 _ hx).2)).symm⟩

def Dominates (M : ZFCModel.{0}) (A Y : M.obj) :=
  (∀ y, M.mem y Y → M.Map y A M.omegaOne) ∧
  (∀ f, M.Map f A M.omegaOne → ∃ y, M.mem y Y ∧
    ∀ x, M.mem x A → M.mem (M.app f x) (M.app y x))

theorem pull_majorants {Y : M.obj} (j : M.AtMost A B) (h : Dominates M B Y) :
    ∃ Z, M.AtMost Z Y ∧ Dominates M A Z := by
  obtain ⟨i,u,l⟩ := j
  obtain ⟨Z,b,w⟩ := count_image Y (push A (push M.omegaOne (M.env i)))
    (fun s => M.Map (s 0) (s 2) (s 3) ∧ ∀ x y z, M.atPair (s 4) x y →
      M.atPair (s 1) y z → M.atPair (s 0) x z) (by sets16410) (by sets16410) (fun y hy => by
    have v := h.1 y hy
    obtain ⟨g,k,e⟩ := precompose u v
    refine ⟨g,⟨k,?_⟩,?_⟩
    · intro x a z p q
      have hx := (pair_domain u p).1
      have r := e x hx
      rw [map_at u p,map_at v q] at r
      exact r ▸ (k.2 _ hx).2
    · rintro d ⟨m,n⟩
      exact map_unique m k (fun _ hx => (map_at m
        (n _ _ _ (u.2 _ hx).2 (v.2 _ (u.2 _ hx).1).2)).trans (e _ hx).symm))
  change ∀ g, M.mem g Z ↔ ∃ y, M.mem y Y ∧ M.Map g A M.omegaOne ∧
    ∀ x a z, M.atPair i x a → M.atPair y a z → M.atPair g x z at w
  refine ⟨Z,b,?_,?_⟩
  · intro g hg
    obtain ⟨_,_,m,_⟩ := (w _).mp hg
    exact m
  intro f v
  obtain ⟨d,m,e⟩ := extend_injection u l v M.laws.omegaOne_spec.2.1
  obtain ⟨y,hy,p⟩ := h.2 d m
  obtain ⟨g,k,t⟩ := precompose u (h.1 _ hy)
  refine ⟨g,(w _).mpr ⟨y,hy,k,?_⟩,?_⟩
  · intro x a z q r
    have hx := (pair_domain u q).1
    have s := t x hx
    rw [map_at u q,map_at (h.1 _ hy) r] at s
    exact s ▸ (k.2 _ hx).2
  intro x hx
  rw [← e _ hx,t _ hx]
  exact p _ (u.2 _ hx).1

end IU1796.Lower
