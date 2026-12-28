import ShuttlePinStream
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

theorem Pinned.realize (t : Pinned V X R K J f T L) (w : Branch V T L b) :
    ∃ F, Solved V X R K J F := by
  obtain ⟨Z,z⟩ := V.cut X (push V.omega (V.env b))
    (fun s => ∃ i n F p, V.mem i (s 1) ∧ V.atPair (s 2) i p ∧
      p = V.ordered n F ∧ V.mem (s 0) F) (by int16410)
  change ∀ x, V.mem x Z ↔ V.mem x X ∧ ∃ i n F p, V.mem i V.omega ∧ V.atPair b i p ∧
    p = V.ordered n F ∧ V.mem x F at z
  have part {i n F p} (a : V.mem i V.omega) (k : V.atPair b i p) (h : p = V.ordered n F) :
      CheckedTo V X R K J f n F := by
    obtain ⟨m,B,r,u⟩ := (t.nodes _).mp (w.1.2 _ a).1
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (r.symm.trans ((map_at w.1 k).trans h))
    exact u
  refine ⟨Z,⟨fun _ a => ((z _).mp a).1,?_⟩,?_⟩
  · intro x a
    obtain ⟨_,i,n,F,p,l,k,h,d⟩ := (z _).mp a
    refine ⟨((part l k h).2.1.2 _ d).1,?_⟩
    rintro ⟨y,a',u⟩
    obtain ⟨_,j,m,B,q,l',k',h',d'⟩ := (z _).mp a'
    rcases V.omega_ord.2.2 _ _ l l' with rfl|e|e
    · obtain ⟨rfl,rfl⟩ := ordered_inj (M := V)
        ((h.symm.trans (map_at w.1 k).symm).trans ((map_at w.1 k').trans h'))
      exact ((part l k h).2.1.2 _ d).2 ⟨_,d',u⟩
    · have r := (t.line w l' _ _ _ k' h').2 i n F p e k h _ d
      exact ((part l' k' h').2.1.2 _ r).2 ⟨_,d',u⟩
    have r := (t.line w l _ _ _ k h).2 j m B q e k' h' _ d'
    exact ((part l k h).2.1.2 _ d).2 ⟨_,r,u⟩
  intro x a
  obtain ⟨m,k⟩ := t.seq.2 _ a
  have c := V.laws.infinity.1.2 _ m
  obtain ⟨n,F,h,s⟩ := (t.nodes _).mp (w.1.2 _ c).1
  have u := (t.line w c _ _ _ (w.1.2 _ c).2 h).1 _ ((V.mem_succ _ _).mpr (.inr rfl))
  apply (s.2.2 _ _ a k u).more
  intro y r
  exact (z _).mpr ⟨s.2.1.1 _ r,_,_,_,_,c,(w.1.2 _ c).2,h,r⟩

theorem pin_down {Y' : E.obj} (u : Count V X)
    (h : Solved E (e.j X) (e.j R) (e.j K) (e.j J) Y') : ∃ F, Solved V X R K J F := by
  obtain ⟨_,_,_,w⟩ := pin_tree u R K J
  obtain ⟨_,q⟩ := w.crossing h
  exact w.realize q

end IU13B2.Dyadic.InternalTree.Loom
