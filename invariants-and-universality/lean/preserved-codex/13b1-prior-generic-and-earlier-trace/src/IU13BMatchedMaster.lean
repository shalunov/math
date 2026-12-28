import IU13BSlotsGraph

namespace IU13B1.Matched
open IU13B1.Slots IU13B1.PrefixFilter
open IU13B1.Stretch IU13B1.BranchLift
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short


open IU13B1.Motion IU13B1.Sparse IU13B2.Dyadic.InternalTree.Reading
variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g))
variable {Y₀ S₀ T₀ B₀ t₀ F₀ w₀ c₀ b₀ ρ σ C' E'₀ J₀ p' q' V₀ n₀ : (s₀.world g).obj}
  (k : Cut V P d J) (d₀ : V.mem d V.omegaTwo) (i : V.mem a d)
  (v : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (v₀ : Carrier (checkInclusion s₀.site (s₀.before g)) R a (segment V G Q) V₀)
variable {r₀ D₀ f₀ U₀ y₀ E₀ x₀ z₁ a₁ f₁ : (s₀.world g).obj}
  {Z₀ Z₁ : Set (s₀.world g).obj} {yes : Bool} {θ : Formula}

variable {P₁ Q₁ A₁ ξ₁ σ₁ ξ₀ W₁ B₁ h₁ I₁ R₁ L₁ π₁ τ₁ j₁ d₁ : (s₀.world g).obj}
  (o₀ : Desk A₀ T₀ I₁ P₁ Q₁ S₀) (m₀ : Frame A₀ P₁ Q₁ R₁ L₁)
  (m : Mounted s₀ X Y U H)
  (d' : Decoded (s₀.world g) yes θ a₁ x₀ z₁ T₀ C' E₀ r₀ D₀ f₀ U₀ y₀ t₀)
  (jt : Restriction (s₀.world g) C' E₀ ξ₀ W₁ B₁ j₁)
  (sl : Slots.Table (s₀.world g) W₁ B₁ R₁ L₁ h₁)
  (ne : (s₀.world g).mem ξ₁ R₁)
  (cp : Stretch.Closed (s₀.world g) T₀ C' E₀ W₁ B₁ j₁)
  (sep : Slots.Images (s₀.world g) T₀ W₁ R₁ L₁ h₁)
  (ws : (s₀.world g).mem W₁ T₀)
  (rs : (s₀.world g).mem R₁ T₀) (ls : (s₀.world g).mem L₁ T₀)
  (entry : GraphRows (s₀.world g) C' j₁ h₁ f₀)
  (rd : Motion.Matrix (s₀.world g) C' d₁ π₁ τ₁ y₀)
  (dom : (s₀.world g).Map d₁ (s₀.world g).omega A₁)
  (rx : real (s₀.world g) x₀) (ry : real (s₀.world g) z₁)
  (graph : GraphName (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k) v))
      ((checkInclusion s₀.site (s₀.before g)).j a) (filterObj s₀.site (s₀.before g))
      ((checkInclusion s₀.site (s₀.before g)).j R) f₁)

include i d₀ o₀ m₀ m d' sl ne rs ls
theorem master [Countable V.obj] :
    let e := checkInclusion s₀.site (s₀.before g)
    let K := s₀.world g
    ∃ η p, K.mem p Y₀ ∧ ∀ {Z},
      Generic (internalOrder (tail_order e (cut_order s₀.it.orderOn k) v)) Z → p ∈ Z →
      let F := Pull K R₁ η Z
      Induced K T₀ R₁ L₁ F ∧ (∃ y ∈ F, Leans K h₁ L₁ (K.app j₁ t₀) y) ∧
        (∀ c ∈ F, ∃ p u, V.mem p R ∧ e.j p ∈ Z ∧ V.atPair p a u ∧ (s₀.before g).name u = c) ∧
        ∃ Y, Generic (tripleOrder A₀) Y ∧ F = Motion.View K R₁ Y := by
  intro e K
  obtain ⟨Y',vv⟩ := quotient_set e R Q a (filter_mem s₀.site (s₀.before g))
    (fun _ j => (s₀.before g).valid _ j)
  obtain ⟨η,h⟩ := port s₀ g A₀ k d₀ i v vv m (C' := R₁) (fun _ j => ((m₀.points _).mp j).1)
  obtain ⟨x,hx,w'⟩ := Slots.cover sl ne (K.app j₁ t₀)
  obtain ⟨c,t,b⟩ := Motion.master o₀ m₀ (sym_bound d'.2.1) hx rs ls
  obtain ⟨p,u,pr,pv,slot,name⟩ := place s₀ g A₀ m t.1
  have o := ord_mem V.laws.omegaTwo_spec.1.1 d₀
  have sub : V.sub (V.succ a) d := fun x hx =>
    ((V.mem_succ _ _).mp hx).elim (o.1 _ i _) (fun a' => a'.symm ▸ i)
  refine ⟨η,e.j p,(v _).mpr ⟨p,⟨cut_inside s₀.right k sub _ pr,pv.2⟩,rfl⟩,?_⟩
  intro Z h₀ mp F
  obtain ⟨Y,y,w,up,down'⟩ := h h₀
  have bc := up p pr mp u slot
  rw [name] at bc
  obtain ⟨l,t₁⟩ := b y bc
  change F = Motion.View K R₁ Y at w
  rw [w]
  exact ⟨l,⟨_,t₁,w'⟩,fun _ j => down' _ j.2,Y,y,rfl⟩



end IU13B1.Matched
