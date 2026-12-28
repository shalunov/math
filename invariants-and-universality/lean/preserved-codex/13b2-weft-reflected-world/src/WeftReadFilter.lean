import WeftSignal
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
variable {φ ψ θ ζ : Formula} {D₀ D₁ Γ π₀ Z J T₁ X₁ Y₁ : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets} {forms : List Formula}

theorem cut_filter (it : Iteration V P L T D₀) (h : PriorSignals V ζ Γ P L)
    (dom : ClosedDomains V P A) (lift₀ : Lifts V P L A) (d : BitGuard V ζ P L Γ A)
    (g : Generic (internalOrder it.orderOn) G) {t : V.obj → E.obj}
    (g₀ : InternalTrace e A G) (i₀ : InternalTrace e A I)
    (z : LocalFilter V P L A I) (v : Induces V e ζ π Γ P A t G) (w : Induces V e ζ π Γ P A t I) :
    I = Trace V A G := by
  have eq (p) (p₀ : V.mem p P) (p₁ : V.mem p A) : p ∈ G ↔ p ∈ I := by
    apply Classical.byContradiction
    intro n
    obtain ⟨b,y,u,l,m,j,f⟩ := first_difference it i₀ g₀ p₀ p₁ n
    apply j
    rw [v _ u l,w _ u l]
    refine forall_congr' fun a => forall_congr' fun x => imp_congr_right fun yx =>
      exists_congr fun _ => and_congr_left fun _ => and_congr_right fun _ =>
        forall_congr' fun _ => imp_congr_right fun i => iff_congr Iff.rfl ?_
    exact local_bits it h dom lift₀ d g z u l yx (f a (m _ ⟨_,yx⟩)) i
  ext p
  exact ⟨fun l => ⟨(z.inside _ l).1,(eq _ (z.inside _ l).2 (z.inside _ l).1).mpr l⟩,
    fun l => (eq _ (g.valid _ l.2) l.1).mp l.2⟩

theorem cut_trace (it : Iteration V P L T D₀) (h : PriorSignals V ζ Γ P L)
    (dom : ClosedDomains V P A) (lift₀ : Lifts V P L A) (d : BitGuard V ζ P L Γ A)
    (g : Generic (internalOrder it.orderOn) G) {t : V.obj → E.obj}
    (z : LocalFilter V P L A (Trace V A G)) (v : Induces V e ζ π Γ P A t G) :
    Induces V e ζ π Γ P A t (Trace V A G) := by
  intro p m n
  refine (and_iff_right n).trans ((v _ m n).trans ?_)
  refine forall_congr' fun a => forall_congr' fun x => imp_congr_right fun yx =>
    exists_congr fun _ => and_congr_left fun _ => and_congr_right fun _ =>
      forall_congr' fun _ => imp_congr_right fun i => iff_congr Iff.rfl ?_
  exact local_bits it h dom lift₀ d g z m n yx (fun _ _ w _ => (and_iff_right w).symm) i

theorem cut_narrow (v : PriorSignals V ζ Γ P L)
    (h : Network V ζ Γ P b X Y T₁ S) : Narrow V X Y T₁ S := by
  intro i a n j m u y _ t r d
  obtain ⟨x,x₀,x₁⟩ := (h.2.2.1 _ _ _ _ u y t r).mp d
  have p₀ := (h.1 _ u).mp m
  obtain ⟨j₀,j₁,_⟩ := v _ _ _ _ _ p₀ x₀ x₁
  exact (h.2.2.2 _ _ u r).mpr ⟨p₀,j₀,_,⟨_,x₀⟩,j₁⟩

end IU13B2.Dyadic.InternalTree.Loom
