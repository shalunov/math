import ShuttleBoundInputs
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

def UniformLevel (V : ZFCModel.{0}) (X i N M : V.obj) :=
  Count V X ∧ V.mem i X ∧ ∀ u, V.mem u N ∨ V.mem u M →
    ∃ L K R g, u = description V X L K i ∧ Circuit V X L R g

theorem side_level (g : Generic (first V) G)
    (a : Circuit V X Y Z F) (u : V.mem i X) (c : compiled V X Y K π i f)
    (b : V.Map f (C V) D) {n m : (Ext g).obj} (s : signBank g B D f n m) :
    let j := checkInclusion (pres V) g
    UniformLevel (Ext g) (j.j (V.succ X)) (j.j i) n m := by
  intro j
  have y := lift_bound j (succ_small a.1)
  rw [j.natural] at y
  refine ⟨y,(j.mem _ _).mpr ((V.mem_succ _ _).mpr (.inl u)),?_⟩
  intro v w
  have k : ∃ x, (Ext g).mem x (j.j (C V)) ∧ (Ext g).atPair (j.j f) x v := by
    rcases w with q|q
    · obtain ⟨_,x,_,l,_,_,r,_⟩ := (s.1 _).mp q
      exact ⟨x,l,r⟩
    obtain ⟨_,x,_,l,_,_,r,_⟩ := (s.2.1 _).mp q
    exact ⟨x,l,r⟩
  obtain ⟨x,l,r⟩ := k
  obtain ⟨x,t,rfl⟩ := (j.members _ _).mp l
  obtain ⟨L',K',k',z⟩ := c _ t
  obtain ⟨R,g',w'⟩ := section_rank a k'
  refine ⟨_,j.j K',_,_,?_,w'.up j⟩
  have h := (map_at (lift_map j b) r).symm.trans ((lift_app j b t).trans (congrArg j.j z))
  simpa only [description,j.ordered] using h

theorem UniformLevel.restrict (h : UniformLevel V X i N B)
    (s : V.sub n N) (r : V.sub m B) : UniformLevel V X i n m :=
  ⟨h.1,h.2.1,fun _ c => h.2.2 _ (c.imp (s _) (r _))⟩

end IU13B2.Dyadic.InternalTree.Loom
