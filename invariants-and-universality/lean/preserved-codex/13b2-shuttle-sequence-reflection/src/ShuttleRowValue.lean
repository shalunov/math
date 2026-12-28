import ShuttleRows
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

theorem row_value (c : Collapse V H A U f forms) (t : V.mem T A) (m : V.mem P A)
    (b : V.mem N A) (d : rowName V P T F N)
    (w : localLabels V (V.app f P) (V.app f T)) (j : Inclusion V E)
    {B : E.obj} (v : Visible j B (ownFilter V A f G))
    (p₀ : V.mem p A) (p₁ : V.mem p P) (p₂ : p ∈ G) (x : E.obj) :
    E.mem x (interpret E B (j.j (V.app f N))) ↔
      ∃ i, V.mem i V.omega ∧ j.j i = x ∧ ∃ q ∈ G, V.mem q A ∧ V.mem q P ∧ V.mem q (V.app F i) := by
  have a := (v _).mpr ⟨_,(own_iff c p₀).mpr p₂,rfl⟩
  have o := (j.mem _ _).mpr ((c.reflects p₀ m).mpr p₁)
  have val {i u} (r : V.mem i V.omega) (h : V.atPair (V.app f T) i u) :
      interpret E B (j.j u) = j.j i :=
    eval_digit (port_labels j w) a o ((digit j _).mpr ⟨_,r,rfl⟩) ((j.graph _ _ _).mpr h)
  rw [visible_members v]
  constructor
  · rintro ⟨u,⟨q,l,k⟩,rfl⟩
    obtain ⟨q',q₀,q₁,rfl,i,r,h,y⟩ := (row_live c t b d _ _).mp k
    exact ⟨_,r,(val r h).symm,_,(own_iff c q₀).mp l,q₀,q₁,y⟩
  rintro ⟨i,r,rfl,q,l,q₀,q₁,y⟩
  obtain ⟨u,h⟩ := w.1 _ r
  exact ⟨u,⟨_,(own_iff c q₀).mpr l,(row_live c t b d _ _).mpr
    ⟨_,q₀,q₁,rfl,_,r,h,y⟩⟩,val r h⟩

theorem own_filter_object (c : Collapse V H A U f forms) (j : Inclusion V E)
    (h : InternalTrace j A G) : ∃ B, Visible j B (ownFilter V A f G) := by
  obtain ⟨X,k⟩ := h
  obtain ⟨B,d⟩ := E.cut (j.j U) (push X (push (j.j A) (E.env (j.j f))))
    (fun s => ∃ p, E.mem p (s 1) ∧ E.mem p (s 2) ∧ E.atPair (s 3) p (s 0)) (by int16410)
  refine ⟨_,fun x => (d _).trans ?_⟩
  constructor
  · rintro ⟨u,p,b,a,e⟩
    obtain ⟨q,i,rfl⟩ := (j.members _ _).mp a
    obtain ⟨y,_,rfl⟩ := (j.members _ _).mp u
    exact ⟨y,⟨q,i,(k _ i).mp b,map_at c.maps.1 ((j.graph _ _ _).mp e)⟩,rfl⟩
  rintro ⟨_,⟨q,i,y,rfl⟩,rfl⟩
  exact ⟨(j.mem _ _).mpr (c.maps.1.2 _ i).1,_,(k _ i).mpr y,(j.mem _ _).mpr i,
    (j.graph _ _ _).mpr (c.maps.1.2 _ i).2⟩

end IU13B2.Dyadic.InternalTree.Loom
