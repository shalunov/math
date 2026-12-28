import IU13BTowerKernel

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


def Slice (M : ZFCModel.{0}) (F d n A : M.obj) :=
  ∀ x, M.mem x A ↔ M.mem x F ∧ ∃ i, M.atPair d x i ∧ M.mem i n

theorem slices (M : ZFCModel.{0}) (F d : M.obj) :
    ∃ i, M.Map i M.omega (M.power F) ∧ ∀ n, M.mem n M.omega → Slice M F d n (M.app i n) := by
  obtain ⟨_,r⟩ := M.relate M.omega (M.power F) (push F (M.env d))
    (fun s => Slice M (s 2) (s 3) (s 0) (s 1)) (by unfold Slice; int16410)
  change M.Rel M.omega (M.power F) _ (Slice M F d) at r
  apply select r
  intro n _
  obtain ⟨A,e⟩ := M.cut F (push d (M.env n))
    (fun s => ∃ i, M.atPair (s 1) (s 0) i ∧ M.mem i (s 2)) (by int16410)
  exact ⟨A,(M.laws.power_spec _ _).mpr (fun _ j => ((e _).mp j).1),e⟩

theorem bound (h : Slice M F d n A) (m : M.Map d F M.omega) (v : M.InjOn d F) :
    M.AtMost A n := by
  have l : M.sub A F := fun _ b => ((h _).mp b).1
  obtain ⟨j,t,r⟩ := Wadge.restrict_map m l
  have eq (a) (b : M.mem a A) := (map_at m (r _ (t.2 _ b).2)).symm
  refine ⟨j,⟨t.1,fun _ b => ⟨?_,(t.2 _ b).2⟩⟩,?_⟩
  · obtain ⟨_,_,c,k⟩ := (h _).mp b
    rwa [eq _ b,map_at m c]
  intro i k b c z
  rw [eq _ b,eq _ c] at z
  exact v _ _ (l _ b) (l _ c) z

theorem pair_index (m : M.Map d F M.omega) (a : M.mem s F) (b : M.mem t F) :
    ∃ n, M.mem n M.omega ∧ ∀ A, Slice M F d n A → M.mem s A ∧ M.mem t A := by
  obtain ⟨i,u⟩ := m.2 _ a
  obtain ⟨j,v⟩ := m.2 _ b
  have h : ∃ n, M.mem n M.omega ∧ M.mem (M.app d s) n ∧ M.mem (M.app d t) n := by
    rcases M.omega_ord.2.2 _ _ i j with e|e|e
    · exact ⟨_,M.laws.infinity.1.2 _ j,(M.mem_succ _ _).mpr (.inr e),
        (M.mem_succ _ _).mpr (.inr rfl)⟩
    · exact ⟨_,M.laws.infinity.1.2 _ j,(M.mem_succ _ _).mpr (.inl e),
        (M.mem_succ _ _).mpr (.inr rfl)⟩
    exact ⟨_,M.laws.infinity.1.2 _ i,(M.mem_succ _ _).mpr (.inr rfl),
        (M.mem_succ _ _).mpr (.inl e)⟩
  obtain ⟨n,k,p,q⟩ := h
  exact ⟨n,k,fun A l => ⟨(l _).mpr ⟨a,_,u,p⟩,(l _).mpr ⟨b,_,v,q⟩⟩⟩

end IU13B1.Towers
