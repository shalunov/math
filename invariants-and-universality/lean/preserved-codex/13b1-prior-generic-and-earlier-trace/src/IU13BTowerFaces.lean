import IU13BTowerList

namespace IU13B1.Towers
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}


def Face (M : ZFCModel.{0}) (i d π ρ κ n h : M.obj) :=
  ∃ A, M.atPair i n A ∧ M.Map h A κ ∧ Reads M d π ρ A h

def StepAt (M : ZFCModel.{0}) (i d π ρ κ x y : M.obj) :=
  ∃ n h m g, x = M.ordered n h ∧ m = M.succ n ∧ y = M.ordered m g ∧
    Face M i d π ρ κ n h ∧ Face M i d π ρ κ m g ∧ M.sub h g

def Levels (M : ZFCModel.{0}) (i d π ρ κ P T E : M.obj) :=
  M.Product M.omega (M.power P) T ∧ M.Rel T T E (StepAt M i d π ρ κ)

theorem levels (M : ZFCModel.{0}) (i d π ρ κ P : M.obj) :
    ∃ T E, Levels M i d π ρ κ P T E := by
  obtain ⟨T,h⟩ := M.cartesian M.omega (M.power P)
  obtain ⟨E,k⟩ := M.relate T T (push i (push d (push π (push ρ (M.env κ)))))
    (fun s => StepAt M (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1))
    (by unfold StepAt Face Reads Bit Address; sets16410)
  exact ⟨T,E,h,k⟩

theorem Face.data (v : Sequence M F d π ρ κ μ P S i ν)
    (m : M.Map d F M.omega) (b : M.mem n M.omega) (h₀ : Face M i d π ρ κ n h) :
    M.Map h (M.app i n) κ ∧ Diagram M d π ρ (M.app i n) h := by
  obtain ⟨_,u₀,t,e⟩ := h₀
  obtain rfl := map_at v.1 u₀
  exact ⟨t,(reads m (fun _ j₀ => (((v.2.2 n b).1 _).mp j₀).1) t).mp e⟩

theorem Levels.point (l : Levels M i d π ρ κ P T E)
    (u₀ : M.mem (M.ordered n g) T) : M.mem n M.omega ∧ M.mem g (M.power P) := by
  obtain ⟨_,_,a₀,b,c⟩ := (l.1 _).mp u₀
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) c
  exact ⟨a₀,b⟩

end IU13B1.Towers
