import IU13BProjectionNormal

namespace IU13B1.Projection
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}


def Below (M : ZFCModel.{0}) (n X f : M.obj) :=
  ∀ x, M.mem x X → M.Map (M.app f x) n x

theorem press (d : M.Ordinal κ) (u : Ultra M κ μ) (o : Normal M κ μ)
    (v : M.mem X μ) (m : M.Map f X T) (g : Below M n X f) (j : M.mem i n) :
    ∃ B, M.mem B μ ∧ M.sub B X ∧ ∃ z, ∀ x, M.mem x B →
      ∃ a, M.atPair f x a ∧ M.atPair a i z := by
  obtain ⟨_,r⟩ := M.relate X κ (push f (M.env i))
    (fun e => ∃ a, M.atPair (e 2) (e 0) a ∧ M.atPair a (e 3) (e 1)) (by int16410)
  change M.Rel _ _ _ (fun x z => ∃ a, M.atPair f x a ∧ M.atPair a i z) at r
  obtain ⟨p,k,t⟩ := select r (by
    intro x b
    obtain ⟨z,s⟩ := (g _ b).2 _ j
    exact ⟨_,d.1 _ (u.sets _ v _ b) _ z,_,(m.2 _ b).2,s⟩)
  have h (x) (b : M.mem x X) : M.mem (M.app p x) x := by
    obtain ⟨a,r,t⟩ := t _ b
    rw [←map_at m r] at t
    exact (pair_domain (g _ b) t).2
  obtain ⟨z,B,_,c,q,e⟩ := o X p v k h
  exact ⟨_,c,q,z,fun _ l => (e _ l) ▸ t _ (q _ l)⟩

theorem press_rows (d : M.Ordinal κ) (u : Ultra M κ μ) (o : Normal M κ μ)
    (i : M.mem n κ) (v : M.mem X μ) (m : M.Map f X T) (g : Below M n X f) :
    ∃ B, M.mem B μ ∧ M.sub B X ∧ ∀ x y, M.mem x B → M.mem y B → M.app f x = M.app f y := by
  obtain ⟨_,r⟩ := M.relate n μ (push X (M.env f))
    (fun t => M.sub (t 1) (t 2) ∧ ∃ z, ∀ x, M.mem x (t 1) →
      ∃ a, M.atPair (t 3) x a ∧ M.atPair a (t 0) z) (by int16410)
  change M.Rel n μ _ (fun i B => M.sub B X ∧ ∃ z, ∀ x, M.mem x B →
    ∃ a, M.atPair f x a ∧ M.atPair a i z) at r
  obtain ⟨b,p,t⟩ := select r (fun _ j => press d u o v m g j)
  obtain ⟨Y,y,k⟩ := u.complete _ _ i p
  obtain ⟨B,c,s,l⟩ := u.inter _ _ v y
  have agree (x z) (hx : M.mem x B) (hz : M.mem z B) (i) (hi : M.mem i n) :
      M.app (M.app f x) i = M.app (M.app f z) i := by
    obtain ⟨_,w,a⟩ := t _ hi
    obtain ⟨_,p₁,p₂⟩ := a _ (k _ hi _ (l _ hx))
    obtain ⟨_,q₁,q₂⟩ := a _ (k _ hi _ (l _ hz))
    rw [←map_at m p₁] at p₂
    rw [←map_at m q₁] at q₂
    exact (map_at (g _ (s _ hx)) p₂).trans (map_at (g _ (s _ hz)) q₂).symm
  have sub (x z) (hx : M.mem x B) (hz : M.mem z B) : M.sub (M.app f x) (M.app f z) := by
    intro a ha
    obtain ⟨j,b,rfl⟩ := (g _ (s _ hx)).1 _ ha
    rw [agree _ _ hx hz _ b]
    exact ((g _ (s _ hz)).2 _ b).2
  exact ⟨B,c,s,fun _ _ hx hz => M.laws.ext _ _ fun _ =>
    ⟨sub _ _ hx hz _,sub _ _ hz hx _⟩⟩

end IU13B1.Projection
