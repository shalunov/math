import LoomDigit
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
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


theorem read_step {θ : Formula} {T₁ T₂ : V.obj} (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q R a) (m : Mounted s Y X T₁ T₂)
    (M : Presentation (internalOrder s.it.orderOn)) (g : Generic (internalOrder s.it.orderOn) G)
    (h : Grid V π) (b : Numbering V B k)
    (w : Sheet s.site π k N U F) (e₀ : Encodes θ Rise.Light) :
    let E := extension M g
    let e := checkInclusion M g
    ∃ D t : E.obj, Obtained s M g k D t ∧
      ∀ p x y, V.mem p P → Bank13B2.Prefix V p a x → Bank13B2.Prefix V p (V.succ a) y →
        (y ∈ G ↔ x ∈ G ∧ ∀ u, V.atPair p a u →
          ReadAt V e (Cross.segment V G Q) θ π s.site.carrier s.site.edges U F u t) := by
  intro E e
  obtain ⟨D,t,o,_,_,r⟩ := exact_slot s m M g b
  refine ⟨D,t,o,?_⟩
  obtain ⟨j,A,_,_,_,l,_,v,_,_,t₀,_⟩ := o
  have z := (support_test sys g (blank sys.iter)).mpr (by
    rintro _ ⟨_,y⟩
    exact (V.laws.empty_spec _ y).elim)
  intro p x y p₀ pr py
  apply (r _ _ _ p₀ pr py).trans
  refine and_congr_right fun x₀ => forall_congr' fun u => imp_congr_right fun l₀ => ?_
  obtain ⟨u₀,u₁,_,z₀,d⟩ := at_prefix_entry s m g w A e₀ z p₀ pr x₀ l₀
  have a := draw_up j e l h b u₀ z₀ d
  have e₁ : E.mem (interpret E D (e.j u)) (interpret E D (e.j Y)) := by
    rw [← v u,← v Y]
    exact (j.mem _ _).mpr u₁
  have a' := draw_iff a.1 a.2 t₀
  rw [v u] at a'
  exact (and_iff_right e₁).trans a'

end IU13B2.Dyadic.InternalTree.Loom
