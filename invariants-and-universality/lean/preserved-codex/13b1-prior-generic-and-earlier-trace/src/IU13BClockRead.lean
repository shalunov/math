import IU13BClockFlags

namespace IU13B1.Clock
open IU13B1.Views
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

open IU13B1.Towers IU13B.ModelBT.Wadge.Safety
variable {B₀ V₀ J₀ μ₀ ξ η γ i₁ q₀ z₀ z₁ : M.obj}


variable {F₀ G₀ D₀ H₀ L₀ L N : M.obj}


structure Readouts (M : ZFCModel.{0}) (D H U V : M.obj) : Prop where
  in_h : M.sub H D
  in_u : M.sub U H
  in_v : M.sub V H
  values : ∀ i x e u v p s, M.mem i M.omega → State M (M.succ i) x e u v p s →
    M.mem p D → M.sub u e → M.sub v e →
      (M.mem i e ↔ M.mem p H) ∧ (M.mem i u ↔ M.mem p U) ∧ (M.mem i v ↔ M.mem p V)

theorem readouts (M : ZFCModel.{0}) (D : M.obj) : ∃ H U V, Readouts M D H U V := by
  obtain ⟨H,h₁⟩ := M.cut D (M.env M.omega) (fun t => ∃ i j x e u v s, M.mem i (t 1) ∧ j = M.succ i ∧
      State M j x e u v (t 0) s ∧ M.mem i e)
    (by unfold State View Wadge.part; sets16410)
  obtain ⟨U,h₂⟩ := M.cut H (M.env M.omega) (fun t => ∃ i j x e u v s, M.mem i (t 1) ∧ j = M.succ i ∧
      State M j x e u v (t 0) s ∧ M.mem i u)
    (by unfold State View Wadge.part; sets16410)
  obtain ⟨V,h₃⟩ := M.cut H (M.env M.omega) (fun t => ∃ i j x e u v s, M.mem i (t 1) ∧ j = M.succ i ∧
      State M j x e u v (t 0) s ∧ M.mem i v)
    (by unfold State View Wadge.part; sets16410)
  refine ⟨H,U,V,fun _ l => ((h₁ _).mp l).1,fun _ l => ((h₂ _).mp l).1,
    fun _ l => ((h₃ _).mp l).1,?_⟩
  intro i x e u v p s hi st hp ue ve
  have hit (m : M.mem i e) := (h₁ p).mpr ⟨hp,i,_,x,e,u,v,s,hi,rfl,st,m⟩
  refine ⟨⟨hit,?_⟩,⟨fun m => (h₂ p).mpr ⟨hit (ue _ m),i,_,x,e,u,v,s,hi,rfl,st,m⟩,?_⟩,
    ⟨fun m => (h₃ p).mpr ⟨hit (ve _ m),i,_,x,e,u,v,s,hi,rfl,st,m⟩,?_⟩⟩
  · intro m
    obtain ⟨_,_,_,_,_,_,_,_,hj,rfl,b',n'⟩ := (h₁ p).mp m
    exact (agree hi hj st b').2.1.mpr n'
  · intro m
    obtain ⟨_,_,_,_,_,_,_,_,hj,rfl,b',n'⟩ := (h₂ p).mp m
    exact (agree hi hj st b').2.2.1.mpr n'
  intro m
  obtain ⟨_,_,_,_,_,_,_,_,hj,rfl,b',n'⟩ := (h₃ p).mp m
  exact (agree hi hj st b').2.2.2.mpr n'

end IU13B1.Clock
