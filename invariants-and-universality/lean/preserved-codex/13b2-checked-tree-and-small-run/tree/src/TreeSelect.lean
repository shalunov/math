import TreeAtomic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open Fragment FirstTrace IU11121.Forcing IU11121.Extension
variable {forms : List Formula}

abbrev Bin (V : ZFCModel.{0}) := V.obj → V.obj → V.obj → Prop
abbrev Ter (V : ZFCModel.{0}) := V.obj → V.obj → V.obj → V.obj → Prop

def Finds (V : ZFCModel.{0}) (H : V.obj) (P : Bin V) (A : V.obj) :=
  ∀ x y, V.mem x A → V.mem y A → (∃ z, V.mem z H ∧ P x y z) →
    ∃ z, V.mem z A ∧ P x y z

def Finds3 (V : ZFCModel.{0}) (H : V.obj) (P : Ter V) (A : V.obj) :=
  Tuples V A → ∀ x y w, V.mem x A → V.mem y A → V.mem w A →
    (∃ z, V.mem z H ∧ P x y w z) → ∃ z, V.mem z A ∧ P x y w z

theorem find2 (V : ZFCModel.{0}) (H : V.obj) (P : Ter V) (e : V.obj)
    (d : ∀ a b c i, V.D (fun s => P (s a) (s b) (s c) (s i))) :
    Enough V H (Finds V H (P e)) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨_,r⟩ := V.relate T H (V.env e)
    (fun s => ∃ x y, s 0 = V.ordered x y ∧ P (s 2) x y (s 1))
    (by apply D.some; apply D.some; apply D.both; apply D.orderedEq; apply d)
  apply (collect t r).apply
  rintro A _ g x y a b ⟨z,l,n⟩
  obtain ⟨_,m,_,_,w,h⟩ := g _ _ a b ⟨_,l,x,y,rfl,n⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) w
  exact ⟨_,m,h⟩

theorem find3 (V : ZFCModel.{0}) (H : V.obj) (P : V.obj → Ter V) (e : V.obj)
    (d : ∀ a b c i j, V.D (fun s => P (s a) (s b) (s c) (s i) (s j))) :
    Enough V H (Finds3 V H (P e)) := by
  have u := find2 V H (fun a b c z => ∃ x y, b = V.ordered x y ∧ P a x y c z) e
    (by intro a b c i; apply D.some; apply D.some; apply D.both; apply D.orderedEq; apply d)
  apply u.apply
  rintro A _ g t x y w a b c ⟨z,l,n⟩
  obtain ⟨_,m,_,_,v,h⟩ := g _ _ (t _ _ a b) c ⟨_,l,x,y,rfl,n⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) v
  exact ⟨_,m,h⟩

def DenseTest (V : ZFCModel.{0}) (D : Ter V) (P E x y B : V.obj) :=
  ∀ p, V.mem p B ↔ V.mem p P ∧ D E p x y

def Requests (V : ZFCModel.{0}) (D : Ter V) (A : V.obj) :=
  ∀ x y, V.mem x A → V.mem y A →
    ∃ B, V.mem B A ∧ DenseTest V D (pres V).carrier (pres V).edges x y B

theorem request (h : Universe V k χ H) (p : V.mem (pres V).carrier H) (P₀ : Ter V)
    (d : ∀ a b c i, V.D (fun s => P₀ (s a) (s b) (s c) (s i))) :
    Enough V H (Requests V P₀) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨_,r⟩ := V.relate T H (push (pres V).carrier (V.env (pres V).edges))
    (fun s => ∃ x y, s 0 = V.ordered x y ∧ DenseTest V P₀ (s 2) (s 3) x y (s 1)) (by
      apply D.some; apply D.some; apply D.both; apply D.orderedEq; unfold DenseTest
      apply D.every; apply D.iff; apply D.atom; apply D.both; apply D.atom; apply d)
  apply (collect t r).apply
  intro A _ g x y a b
  obtain ⟨_,u⟩ := V.cut (pres V).carrier (push (pres V).edges (push x (V.env y)))
    (fun e => P₀ (e 1) (e 0) (e 2) (e 3)) (d 1 0 2 3)
  obtain ⟨_,m,_,_,v,l⟩ := g _ _ a b ⟨_,h.subset p (fun _ z => ((u _).mp z).1),x,y,rfl,u⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) v
  exact ⟨_,m,l⟩

end IU13B2.Dyadic.InternalTree
