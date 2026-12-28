import LoomGuards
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


variable {I : Set V.obj} {Γ : V.obj} {θ ζ : Formula}

def InternalTrace (e : Inclusion V E) (A : V.obj) (I : Set V.obj) :=
  ∃ X, ∀ y, V.mem y A → (E.mem (e.j y) X ↔ y ∈ I)

theorem first_difference (it : Iteration V P L T D₀)
    (v : InternalTrace e A I) (w : InternalTrace e A G)
    (p₀ : V.mem p P) (p₁ : V.mem p A) (n : ¬ (p ∈ G ↔ p ∈ I)) :
    ∃ b y, V.mem y P ∧ V.mem y A ∧ early V y b ∧ ¬ (y ∈ G ↔ y ∈ I) ∧
      ∀ a, V.mem a b → ∀ x, V.mem x P → V.mem x A → early V x a → (x ∈ G ↔ x ∈ I) := by
  obtain ⟨X,i⟩ := v
  obtain ⟨Y,j⟩ := w
  obtain ⟨T₀,t⟩ := V.relate (V.succ V.omegaTwo) P (V.env A)
    (fun s => V.mem (s 1) (s 2) ∧ early V (s 1) (s 0)) (by unfold early support; int16410)
  change V.Rel (V.succ V.omegaTwo) P T₀ (fun a p => V.mem p A ∧ early V p a) at t
  let S := V.succ V.omegaTwo
  obtain ⟨B,b⟩ := E.cut (e.j S) (push (e.j P) (push (e.j T₀) (push Y (E.env X))))
    (fun s => ∃ x, E.mem x (s 1) ∧ E.atPair (s 2) (s 0) x ∧
      ¬ (E.mem x (s 3) ↔ E.mem x (s 4))) (by int16410)
  have u (a) (a₀ : V.mem a S) :
      E.mem (e.j a) B ↔ ∃ x, V.mem x P ∧ V.mem x A ∧ early V x a ∧ ¬ (x ∈ G ↔ x ∈ I) := by
    rw [b,and_iff_right ((e.mem _ _).mpr a₀)]
    constructor
    · rintro ⟨x,m,l,d⟩
      obtain ⟨y,z,rfl⟩ := (e.members _ _).mp m
      obtain ⟨h,h'⟩ := (t.2 _ _ a₀ z).mp ((e.graph _ _ _).mp l)
      exact ⟨_,z,h,h',fun v => d ((j _ h).trans (v.trans (i _ h).symm))⟩
    rintro ⟨x,m,l,c,d⟩
    exact ⟨_,(e.mem _ _).mpr m,(e.graph _ _ _).mpr ((t.2 _ _ a₀ m).mpr ⟨l,c⟩),
      fun v => d ((j _ l).symm.trans (v.trans (i _ l)))⟩
  obtain ⟨_,_,h,k⟩ := it.supports _ p₀
  have m := (u _ (end_mem V V.omegaTwo)).mpr ⟨_,p₀,p₁,fun _ v => h _ ((k _).mp v),n⟩
  obtain ⟨a,l,y⟩ := E.laws.foundation B fun r => E.laws.empty_spec _ (r ▸ m)
  obtain ⟨a',a₀,rfl⟩ := (e.members _ _).mp ((b _).mp l).1
  obtain ⟨x,c,d,f,g⟩ := (u _ a₀).mp l
  refine ⟨a',x,c,d,f,g,?_⟩
  intro z t₀ q v r l₀
  have z₀ : V.mem z S := by
    rcases (V.mem_succ _ _).mp a₀ with e|rfl
    · exact (V.mem_succ _ _).mpr (.inl (V.laws.omegaTwo_spec.1.1.1 _ e _ t₀))
    exact (V.mem_succ _ _).mpr (.inl t₀)
  exact Classical.byContradiction fun d => y _ ((e.mem _ _).mpr t₀)
    ((u _ z₀).mpr ⟨_,v,r,l₀,d⟩)

end IU13B2.Dyadic.InternalTree.Loom
