import WeftElementary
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
open SyntaxAll

def CodeStrength (M : ZFCModel.{0}) (o δ A κ l : M.obj) :=
  ∀ θ, M.Ordinal θ → M.mem δ θ →
    ∃ H N j X Y C₀ d, CodeLevels M θ H ∧ M.isTrans N ∧
      M.atPair H θ X ∧ M.atPair H l Y ∧ internalElementary M o X N j ∧
      M.mem A X ∧ M.mem κ X ∧ M.atPair j A C₀ ∧ M.atPair j κ d ∧
      (∀ i, M.mem i κ → M.atPair j i i) ∧ M.mem l d ∧
      M.sub Y N ∧ ∀ x, M.mem x Y → (M.mem x A ↔ M.mem x C₀)

theorem ord_form (i : Nat) : Uniform (fun M s => M.Ordinal (s i)) := by
  unfold Sets.Ordinal Sets.isTrans
  packetFO

theorem strength_form (o δ A κ l : Nat) :
    Uniform (fun M s => CodeStrength M (s o) (s δ) (s A) (s κ) (s l)) := by
  unfold CodeStrength Sets.isTrans
  repeat first | apply levels_form | apply elementary_form | apply ord_form | apply SyntaxAll.entryF |
    apply subF | apply memF | apply SyntaxAll.cond | apply con | apply toF | apply allF | apply exF

theorem strength_code (p : V.mem l δ) :
    CodeStrength V V.omega δ A κ l ↔ Strength V δ A κ l := by
  refine forall_congr' fun θ => imp_congr_right fun o => imp_congr_right fun m => ?_
  constructor
  · rintro ⟨H,N,j,X,Y,C₀,d,h,t,x,y,u,k,r,s,b,v,w,a,c⟩
    have h' := (levels_code o).mp h
    obtain ⟨_,g⟩ := h'.1
    have e' := elementary_code.mp u
    obtain rfl := map_at g x
    obtain rfl := map_at g y
    obtain rfl := map_at e'.1 s
    obtain rfl := map_at e'.1 b
    exact ⟨H,N,j,h',t,e',k,r,fun _ i => map_at e'.1 (v _ i),w,a,c⟩
  rintro ⟨H,N,j,h,t,u,k,r,z,w,a,c⟩
  obtain ⟨_,g⟩ := h.1
  have x := end_mem V θ
  have y := (V.mem_succ θ l).mpr (.inl (o.1 _ m _ p))
  refine ⟨H,N,j,_,_,_,_,(levels_code o).mpr h,t,(g.2 _ x).2,(g.2 _ y).2,
    elementary_code.mpr u,k,r,(u.1.2 _ k).2,(u.1.2 _ r).2,?_,w,a,c⟩
  intro i i₀
  obtain ⟨v,v₀,v₁⟩ := (h.2 θ x κ).mp r
  obtain ⟨b,d,e⟩ := (h.2 v ((V.mem_succ _ _).mpr (.inl v₀)) i).mp (v₁ _ i₀)
  have l' := (h.2 θ x i).mpr ⟨b,o.1 _ v₀ _ d,e⟩
  have f := (u.1.2 _ l').2
  rwa [z i i₀] at f

end IU13B2.Dyadic.InternalTree.Loom
