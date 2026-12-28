import LoomTranslate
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
variable {T₁ π₀ Z J : V.obj} {forms : List Formula}

theorem row_criterion (it : Iteration V P L T D₀)
    (h : Network V ζ Γ P b X Y T₁ S) (m : V.Map b V.omega A) (o : V.Onto b V.omega A)
    (j : ClosedDomains V P A) (u : ∀ p ∈ I, V.mem p A)
    {g t F : E.obj} (f : E.Map g (e.j V.omegaTwo) (C E))
    (l : TapeOf E (e.j π) (e.j b) g t) (w : Transport e (Stream V b I) (SetOf E F))
    (i₀ : V.mem i V.omega) :
    Computes E E.omega E.empty E.one (e.j π) (e.j X) (e.j Y) (e.j T₁) t F (e.j i) ↔
      V.mem (V.app b i) P ∧ ∀ a x, V.atPair (V.app b i) a x → At V e I ζ π Γ a x (E.app g (e.j a)) := by
  unfold Computes
  rw [e.mem,h.1 _ i₀]
  refine and_congr_right fun p => ?_
  obtain ⟨_,_,v,r⟩ := it.supports _ p
  have eq (a) (a₀ : V.mem a V.omega) (x) (z : V.atPair (V.app b i) (V.app b a) x) :
      Success E E.omega E.empty E.one (e.j π) (e.j T₁) (e.j i) (e.j a) F t ↔
        At V e I ζ π Γ (V.app b a) x (E.app g (e.j (V.app b a))) := by
    have c := column_transfer m a₀ f l (v _ ((r _).mp ⟨_,z⟩))
    constructor
    · rintro ⟨y,s,a',k,b'⟩
      exact ⟨y,(value_transfer it h o u i₀ a₀ p z w).mp a',column_unique k c ▸ b'⟩
    rintro ⟨y,a',b'⟩
    exact ⟨y,_,(value_transfer it h o u i₀ a₀ p z w).mpr a',c,b'⟩
  constructor
  · intro q a x z
    obtain ⟨a',k,rfl⟩ := o _ (j _ _ p (m.2 _ i₀).1 ⟨_,z⟩)
    exact (eq _ k _ z).mp (q _ ((digit e _).mpr ⟨_,k,rfl⟩)
      ((e.graph _ _ _).mpr ((h.2.1 _ _ i₀ k).mpr ⟨_,z⟩)))
  intro q a k z
  obtain ⟨_,c,rfl⟩ := (digit e _).mp k
  obtain ⟨x,x₀⟩ := (h.2.1 _ _ i₀ c).mp ((e.graph _ _ _).mp z)
  exact (eq _ c _ x₀).mpr (q _ _ x₀)

theorem equation_filter (it : Iteration V P L T D₀) (h : Network V ζ Γ P b X Y T₁ S)
    (m : V.Map b V.omega A) (o : V.Onto b V.omega A) (j : ClosedDomains V P A)
    (u : ∀ p ∈ I, V.mem p A ∧ V.mem p P) {g t F : E.obj}
    (f : E.Map g (e.j V.omegaTwo) (C E)) (l : TapeOf E (e.j π) (e.j b) g t)
    (w : Transport e (Stream V b I) (SetOf E F)) :
    (∀ n, E.mem n E.omega → (E.mem n F ↔
      Computes E E.omega E.empty E.one (e.j π) (e.j X) (e.j Y) (e.j T₁) t F n)) ↔
      Induces V e ζ π Γ P A (fun a => E.app g (e.j a)) I := by
  have a (i) (k : V.mem i V.omega) : E.mem (e.j i) F ↔ V.app b i ∈ I :=
    (w.member _).trans (and_iff_right k)
  have r := fun i (k : V.mem i V.omega) =>
    row_criterion it h m o j (fun _ l => (u _ l).1) f l w k
  constructor
  · intro z p y d
    obtain ⟨i,k,rfl⟩ := o p d
    exact (a _ k).symm.trans ((z _ ((digit e _).mpr ⟨_,k,rfl⟩)).trans
      ((r _ k).trans (and_iff_right y)))
  intro z n y
  obtain ⟨i,k,rfl⟩ := (digit e _).mp y
  refine (a _ k).trans (Iff.trans ?_ (r i k).symm)
  exact ⟨fun x => ⟨(u _ x).2,(z _ (u _ x).2 (m.2 _ k).1).mp x⟩,
    fun x => (z _ x.1 (m.2 _ k).1).mpr x.2⟩

end IU13B2.Dyadic.InternalTree.Loom
