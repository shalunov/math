import RelayDenseValue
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

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

def compatibleHere (V : ZFCModel.{0}) (H o z x y : V.obj) :=
  ∃ X, V.mem X H ∧ realPart V H o X ∧
  ∃ t, V.mem t H ∧ validHere V H o z X t ∧ coupling V o X t x ∧ coupling V o X t y

theorem ciCompatible : codesIn (fun V H r =>
    compatibleHere V H (r 2) (r 3) (r 0) (r 1)) :=
  (ciSome (ciAnd (ciRealPart (2+1) 0) (ciSome (ciAnd (ciValidHere (2+2) (3+2) 1 0) (ciAnd
      (ciCoupling (2+2) 1 0 (0+2)) (ciCoupling (2+2) 1 0 (1+2)))))))

theorem reflect_compatible (W : Stock V) (h : SetAlgebra V H) (p : allSubsets V H)
    (k : V.mem V.omega H) (a : Triple W x) (b : Triple W y)
    (d : compatibleHere V H V.omega V.empty x y) : Rise.Linked W x y := by
  obtain ⟨X,m,s,t,i,v,g,j⟩ := d
  obtain rfl := (real_unique h p k m s).symm
  have u := (full_valid W h p m i).mp v
  exact ⟨_,⟨u,a,coupling_full.mp g⟩,u,b,coupling_full.mp j⟩

theorem local_compatible (h : Basis V U) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (u : TripleDomain V U P Q T L)
    (g : LocalFilter V T L U G) (a : x ∈ G) (b : y ∈ G) :
    compatibleHere V U V.omega V.empty x y := by
  obtain ⟨z,i,j,m⟩ := g.directed _ a _ b
  have c := g.inside _ i
  have d := g.inside _ a
  have e := g.inside _ b
  exact ⟨_,r.space,real_part r,_,c.1,(local_valid r w u).mpr c.2,
    (coupling_exact ⟨h,r.points⟩ c.1 d.1).mpr ((u.edges.2 _ _ c.2 d.2).mp j),
    (coupling_exact ⟨h,r.points⟩ c.1 e.1).mpr ((u.edges.2 _ _ c.2 e.2).mp m)⟩

theorem PrefixView.common_prefix (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (m : V.mem p A) (n : V.mem q A) (i : p ∈ G) (j : q ∈ G) :
    ∃ b, V.mem b A ∧ b ∈ G ∧ V.mem p Q ∧ V.mem q Q ∧ V.atPair L b p ∧ V.atPair L b q := by
  have c := v.w.c
  have r := (v.w.cuts _ _ v.pos s₁.left).1
  have t := (own_local c v.large.transitive v.w.dense r v.w.oldOrder).mp v.gen
  obtain ⟨_,⟨a,b⟩,u,y⟩ := t.directed _ ⟨m,i⟩ _ ⟨n,j⟩
  exact ⟨_,a,b,(t.inside _ ⟨m,i⟩).2,(t.inside _ ⟨n,j⟩).2,u,y⟩

end IU13B2.Dyadic.InternalTree.Loom
