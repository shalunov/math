import LoomHands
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

open Fragment
def PinCuts (V : ZFCModel.{0}) (U : V.obj) :=
  (∀ P Q N S, V.mem P U → V.mem Q U → V.mem N U → V.mem S U →
    ∃ T, V.mem T U ∧ ∀ a, V.mem a T ↔ V.mem a P ∧ ∀ s, V.mem s S → Pin V P Q N s a) ∧
  (∀ P Q N a, V.mem P U → V.mem Q U → V.mem N U → V.mem a U →
    ∃ B, V.mem B U ∧ ∀ q, V.mem q B ↔ V.mem q Q ∧ Support V P N a q) ∧
  (∀ B S, V.mem B U → V.mem S U → ∃ R, V.mem R U ∧ V.Rel B S R (fun q s => StemAt V s q))

theorem regular_pins (h : Universe V k d H) : PinCuts V H := by
  refine ⟨?_,?_,?_⟩
  · intro P Q N S p _ _ _
    obtain ⟨_,t⟩ := V.cut P (push P (push Q (push N (V.env S))))
      (fun e => ∀ s, V.mem s (e 4) → Pin V (e 1) (e 2) (e 3) s (e 0))
      (by unfold Pin Support StemAt Has FirstTrace.Clash FirstTrace.Witness; int16410)
    exact ⟨_,h.subset p (fun _ i => ((t _).mp i).1),t⟩
  · intro P Q N a _ q _ _
    obtain ⟨_,t⟩ := V.cut Q (push P (push N (V.env a)))
      (fun e => Support V (e 1) (e 2) (e 3) (e 0)) (by unfold Support; int16410)
    exact ⟨_,h.subset q (fun _ i => ((t _).mp i).1),t⟩
  intro B S b s
  obtain ⟨_,t⟩ := V.cartesian B S
  obtain ⟨_,r⟩ := V.relate B S (V.env S) (fun e => StemAt V (e 1) (e 0))
    (by unfold StemAt; int16410)
  exact ⟨_,h.subset (small_product h b s t) (fun _ i => (t _).mpr (r.1 _ i)),r⟩

theorem single_in (o : FirstTrace.Fragment V U) (c : PinCuts V U)
    (k : ValidStems W S) (s : SmallIn V U S) (b : V.mem B U)
    (u : V.sub B W.Q) (j : Single V B) : SmallIn V U B := by
  obtain ⟨R,m,h⟩ := c.2.2 _ _ b s.1
  obtain ⟨g,d⟩ := h.map (by
    intro q i
    obtain ⟨x,J,z,rfl⟩ := split_stock W (u _ i)
    refine ⟨x,(k _).mpr ⟨z.1,z.2.2⟩,⟨J,rfl⟩,?_⟩
    rintro y _ ⟨K,e⟩
    exact (ordered_inj (M := V) e).1.symm)
  obtain ⟨_,f,l,p,q⟩ := s
  obtain ⟨z,t,a,w⟩ := o.compose m l g p
  refine ⟨b,z,t,a,?_⟩
  intro x y i e eq
  rw [w _ i,w _ e] at eq
  have v := q _ _ (g.2 _ i).1 (g.2 _ e).1 eq
  exact j _ _ _ i e (d _ i) (v.symm ▸ d _ e)

theorem roster_in (o : FirstTrace.Fragment V U) (c : CountOps V U) (b : SmallIn V U B) :
    ∃ R, V.mem R U ∧ StemCode.Roster V B R := by
  by_cases n : ∃ x, V.mem x B
  · obtain ⟨R,j,t⟩ := c.2.2.2.2 _ b n
    exact ⟨R,j,.inr t⟩
  exact ⟨_,o.empty,.inl ⟨V.laws.ext _ _ (fun x =>
    ⟨fun m => (n ⟨x,m⟩).elim,fun m => (V.laws.empty_spec x m).elim⟩),rfl⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
