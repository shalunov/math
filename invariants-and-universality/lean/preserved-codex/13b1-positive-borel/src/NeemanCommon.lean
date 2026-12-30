import NeemanReadTransfer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {X Y Q κ Λ E F T R L I G σ V P B U K : M.obj}

/-- The small issuer chart is computed before the shift. Its image
then compares even on new representatives of the copied extender. -/
theorem under_level (c : Carrier M Q κ Λ E F T R P G)
    (r : Rectangles M Q κ E F) (h : Local M Q) (k : M.mem κ Q)
    (b : M.mem L Q) (tr : M.isTrans L) (w : LowTerms M Q κ L Λ E U)
    (m : M.Map K U B) (o : M.Onto K U B) (t : M.isTrans B)
    (read : BinaryRecord M F K) : Window M T R U K B := by
  have sub := low_sub c.terms w (h.trans _ b)
  have hit p q (pu : M.mem p U) (qu : M.mem q U) :
      M.atPair R q p ↔ M.mem (M.app K q) (M.app K p) := by
    rw [c.reads.2 _ _ (sub _ qu) (sub _ pu)]
    obtain ⟨f,a,D,_,u,_,s,_,_,rfl⟩ := (w _).mp qu
    obtain ⟨g,z,J,_,v,_,l,_,_,rfl⟩ := (w _).mp pu
    obtain ⟨A,p⟩ := M.cartesian κ κ
    obtain ⟨S,sa,q⟩ := actual_short_binary_test p s l false
    obtain ⟨C,fc⟩ := r.binary _ _ _ u v q _ p sa
    rw [←read _ _ _ _ _ _ _ _ q (m.2 _ qu).2 (m.2 _ pu).2 fc]
    constructor
    · rintro ⟨_,_,_,_,S',C',p',q',t',fc',v'⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) p'
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) q'
      have eq : S' = S := M.laws.ext _ _ fun i => (t' i).trans (q i).symm
      subst S'
      exact (r.single S _ _ fc' fc) ▸ v'
    exact fun a' => ⟨_,_,_,_,_,_,rfl,rfl,q,fc,a'⟩
  refine ⟨sub,m,?_,fun _ _ => trim_representative c.terms w r h k b tr c.reads⟩
  intro p pu y
  constructor
  · intro a
    obtain ⟨q,qu,rfl⟩ := o _ (t _ (m.2 _ pu).1 _ a)
    exact ⟨q,qu,(hit _ _ pu qu).mpr a,rfl⟩
  rintro ⟨q,qu,l',rfl⟩
  exact (hit _ _ pu qu).mp l'

theorem copied_window (c : Carrier M Q κ Λ E (M.app σ F) T R P G)
    (r : Rectangles M Q κ E (M.app σ F)) (h : Local M Q) (k : M.mem κ Q)
    (b : M.mem L Q) (tr : M.isTrans L) (w : LowTerms M Q κ L Λ E (M.app σ V))
    (el : Elementary M Y X σ) (hy : FiniteCore M Y) (tx : M.isTrans X)
    (vy : M.mem V Y) (by' : M.mem B Y) (fy : M.mem F Y) (iy : M.mem I Y)
    (m : M.Map I V B) (o : M.Onto I V B) (t : M.isTrans B)
    (read : BinaryRecord M F I) :
    Window M T R (M.app σ V) (M.app σ I) (M.app σ B) ∧ M.sub (M.app σ B) P := by
  obtain ⟨map,onto⟩ := map_onto_image el hy.trans tx vy by' iy m o
  have win := under_level c r h k b tr w map onto (el.map_trans tx by' t)
    (record_transfer el hy tx fy iy read)
  exact ⟨win,c.includes win onto⟩

end IU13B1.Neeman
