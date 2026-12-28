import IU13BProjectionSigns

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


def Free (M : ZFCModel.{0}) (κ μ f : M.obj) :=
  M.Map f κ κ ∧ ¬∃ X i, M.mem X μ ∧ ∀ x, M.mem x X → M.atPair f x i

def Earlier (M : ZFCModel.{0}) (μ f g : M.obj) :=
  ∃ X, M.mem X μ ∧ ∀ x, M.mem x X →
    ∃ i j, M.atPair f x i ∧ M.atPair g x j ∧ M.mem i j

theorem free_domain (u : Ultra M κ μ) :
    ∃ A, (∀ f, M.mem f A ↔ Free M κ μ f) ∧ ∃ f, M.mem f A := by
  obtain ⟨T,h⟩ := M.map_space κ κ
  obtain ⟨A,d⟩ := M.cut T (M.env μ)
    (fun s => ¬∃ X i, M.mem X (s 1) ∧ ∀ x, M.mem x X → M.atPair (s 0) x i) (by int16410)
  have v (f) : M.mem f A ↔ Free M κ μ f := (d f).trans (and_congr_left fun _ => h f)
  obtain ⟨f,m,j⟩ := M.refl_bound κ
  refine ⟨A,v,f,(v f).mpr ⟨m,?_⟩⟩
  rintro ⟨X,i,k,n⟩
  obtain ⟨a,ha,_⟩ := u.free _ k i
  obtain ⟨b,hb,ne⟩ := u.free _ k a
  exact ne (j b a (u.sets _ k _ hb) (u.sets _ k _ ha)
    ((map_at m (n _ hb)).trans (map_at m (n _ ha)).symm))

theorem descends (u : Ultra M κ μ) (k : M.mem M.omega κ)
    (t : M.Map g M.omega A)
    (r : ∀ i, M.mem i M.omega → Earlier M μ (M.app g (M.succ i)) (M.app g i)) :
    ∃ X, M.mem X μ ∧ ∀ x, M.mem x X →
      ∀ i, M.mem i M.omega → ∃ a b, M.atPair (M.app g (M.succ i)) x a ∧
        M.atPair (M.app g i) x b ∧ M.mem a b := by
  obtain ⟨_,z⟩ := M.relate M.omega μ (M.env g)
    (fun s => ∃ j f h, j = M.succ (s 0) ∧ M.atPair (s 2) j f ∧ M.atPair (s 2) (s 0) h ∧
      ∀ x, M.mem x (s 1) → ∃ a b, M.atPair f x a ∧ M.atPair h x b ∧ M.mem a b)
    (by sets16410)
  change M.Rel _ _ _ (fun i X => ∃ j f h, j = M.succ i ∧ M.atPair g j f ∧ M.atPair g i h ∧
    ∀ x, M.mem x X → ∃ a b, M.atPair f x a ∧ M.atPair h x b ∧ M.mem a b) at z
  obtain ⟨f,m,v⟩ := select z (by
    intro i hi
    obtain ⟨X,a,b⟩ := r i hi
    exact ⟨X,a,_,_,_,rfl,(t.2 _ (M.laws.infinity.1.2 _ hi)).2,(t.2 _ hi).2,b⟩)
  obtain ⟨X,a,b⟩ := u.complete _ _ k m
  refine ⟨X,a,?_⟩
  intro x hx i hi
  obtain ⟨_,_,_,rfl,h,j,l⟩ := v _ hi
  rw [map_at t h,map_at t j]
  exact l _ (b _ hi _ hx)

end IU13B1.Projection
