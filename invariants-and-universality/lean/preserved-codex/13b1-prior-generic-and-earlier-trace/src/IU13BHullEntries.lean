import IU13BHullSpine

namespace IU13B1.Hulls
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

open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}


theorem count_graph (h : graphCS V p) : Count V p := by
  obtain ⟨row,uniq,S,_,c,dom⟩ := h
  obtain ⟨_,k⟩ := V.relate p S (V.env S) (fun s => ∃ y, s 0 = V.ordered (s 1) y) (by int16410)
  change V.Rel p S _ (fun x i => ∃ y, x = V.ordered i y) at k
  apply ZFCModel.trans _ c
  apply disjoint_codes k
  · intro t m
    obtain ⟨x,v,rfl⟩ := row t m
    exact ⟨_,dom _ ⟨v,m⟩,v,rfl⟩
  rintro _ _ x h i _ ⟨y,rfl⟩ ⟨z,rfl⟩
  exact congrArg (V.ordered x) (uniq x y z h i)

structure Packet (V : ZFCModel.{0}) (A d p : V.obj) : Prop where
  small : Count V p
  shape : ∀ z, V.mem z p → ∃ x v, z = V.ordered x v
  single : ∀ x v w, V.atPair p x v → V.atPair p x w → v = w
  location : ∀ x v, V.atPair p x v → V.mem x d ∧ V.mem x A ∧ V.mem v A

variable {M : ZFCModel.{0}} {e : Inclusion V M} {A₁ B₁ H₁ : M.obj}

theorem entries (it : Iteration V P L T D) (b : Cut V P d J)
    (u : Carrier e J a G B₁) (h : Hull M H₁ A₁ l₀) :
    ∀ y, M.mem y B₁ → M.mem y A₁ → Packet M A₁ (e.j d) y := by
  intro y i m
  obtain ⟨p,⟨p₀,_⟩,rfl⟩ := (u _).mp i
  obtain ⟨p₁,p₂⟩ := (b _).mp p₀
  have s := ((it.conditions _).mp p₁).1
  have c := FirstTrace.lift_count e (count_graph s)
  have form (z) (v : M.mem z (e.j p)) :
      ∃ x w, V.atPair p x w ∧ z = M.ordered (e.j x) (e.j w) := by
    obtain ⟨i,t,rfl⟩ := (e.members _ _).mp v
    obtain ⟨x,w,rfl⟩ := s.1 _ t
    exact ⟨x,w,t,e.ordered _ _⟩
  refine ⟨c,?_,?_,?_⟩
  · intro z v
    obtain ⟨_,_,_,r⟩ := form z v
    exact ⟨_,_,r⟩
  · intro x v w l r
    obtain ⟨i,z,g,t⟩ := form _ l
    obtain ⟨j,y,f,q⟩ := form _ r
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) t
    obtain ⟨k,rfl⟩ := ordered_inj (M := M) q
    obtain rfl := e.inj _ _ k
    exact congrArg e.j (s.2.1 _ _ _ g f)
  intro x v l
  obtain ⟨i,z,g,t⟩ := form _ l
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) t
  have row := h.elements _ m c _ l
  have inner := h.elements _ row (Cross.pair_count M _ _) _
    ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  have parts := h.elements _ inner (Cross.pair_count M _ _)
  exact ⟨(e.mem _ _).mpr (p₂ _ ⟨_,g⟩),parts _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),
    parts _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

end IU13B1.Hulls
