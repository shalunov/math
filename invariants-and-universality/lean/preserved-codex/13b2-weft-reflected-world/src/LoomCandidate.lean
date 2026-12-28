import LoomStemTrace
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

theorem order_unique (x : Edges V X Q a L) (y : Edges V X Q a T) : L = T := by
  apply V.laws.ext
  intro i
  constructor
  · intro m
    obtain ⟨_,_,b,d,rfl⟩ := x.1 _ m
    exact (y.2 _ _ b d).mpr ((x.2 _ _ b d).mp m)
  intro m
  obtain ⟨_,_,b,d,rfl⟩ := y.1 _ m
  exact (x.2 _ _ b d).mpr ((y.2 _ _ b d).mp m)

/-- The carrier and comparison names, stem numbering, enumeration of U,
and real decoder are chosen before p and x. The assignment master uses
one fixed candidate, with no elementary-hull or external countability
argument. All assertions about later filters use that same carrier. -/
theorem candidate_read (M : Presentation (tripleOrder W)) (o : StageOps V U)
    (r : FirstTrace.Roster V U X P) (w : Portion V U W.Q Q)
    (q : V.mem Q U) (v : ValidStems W S) (s : V.mem S U) (j : Count V U) :
    ∃ π b d g C₀ N B k l, Codec V U X Q π b d g ∧ V.mem C₀ U ∧ V.mem N U ∧ Checked V P Q C₀ ∧
      Numbering V B k ∧ V.Map l V.omega U ∧ V.Onto l V.omega U ∧
    ∀ p x, V.mem p P → V.mem x Q → Covers V p x →
      ∃ F f R u, LiftPair W U X P Q S p x F f R u (V.app u N) ∧
        V.app u C₀ = Q ∧ StemTrace M P Q F l k x ∧
        (∀ n, V.mem n U → V.sub (V.app u n) V.omega → V.mem (V.app u n) X) ∧
        ∀ n, V.mem n U → Maximal V Q (V.app u N) (V.app u n) →
          OldList V U X (V.app u n) π b d g ∧
          ∃ a, V.mem a F ∧ V.sub p a ∧ Fixed V a (V.app u n) ∧
            Secures V U X P Q a n (V.app u n) ∧ ¬ Cross.Failure W a (V.app u n) ∧
            Predense W (V.app u n) a := by
  obtain ⟨h,y,z,t⟩ := o
  obtain ⟨_,_,i,m,c,u₀⟩ := order_name z t r w q
  obtain ⟨_,_,_,_,codec₀,a₀⟩ := coded_lift h r w q v s j
  obtain ⟨_,_,k⟩ := numbering V
  obtain ⟨_,a,b⟩ := onto_of_small j ⟨_,q⟩
  refine ⟨_,_,_,_,_,_,_,_,_,codec₀,i,m,c,k,a,b,?_⟩
  intro p x l e d
  obtain ⟨_,_,_,_,_,A,n⟩ := a₀ _ _ l e d
  obtain ⟨x₀,eq⟩ := u₀ _ _ _ A.1.filter A.2.1
  obtain rfl := order_unique A.2.2.1 eq
  exact ⟨_,_,_,_,A,x₀,stem_trace M r w A.1 a b k x,(fun _ l => no_new_digits h.1.1 y r A.1.filter A.2.1 l),
    fun _ l m => ⟨n _ l m,securing h.1 r w q v s A.1 eq A.2.1 l m⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
