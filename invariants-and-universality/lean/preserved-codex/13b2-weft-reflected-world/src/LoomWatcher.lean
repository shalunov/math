import LoomImage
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

def Observation (V : ZFCModel.{0}) (ζ : Formula) (π Γ o z x y : V.obj) :=
  ∃ a n p q u m, x = V.ordered a n ∧ y = V.ordered p q ∧ V.atPair p a u ∧
    V.mem m o ∧ Position V π z z z n m ∧ Yes V ζ Γ a u m q

theorem observation_def (V : ZFCModel.{0}) (ζ : Formula) (π Γ o z x y : Nat) :
    V.D (fun s => Observation V ζ (s π) (s Γ) (s o) (s z) (s x) (s y)) := by
  obtain ⟨_,h⟩ := (show Uniform (fun M s => Observation M ζ (s π) (s Γ) (s o) (s z) (s x) (s y)) by
    unfold Observation Position Address
    repeat first | apply yesF | apply pairF | apply SyntaxAll.entryF | apply memF | apply con | apply exF)
  exact ⟨_,h V⟩

def Watcher (V : ZFCModel.{0}) (ζ : Formula) (π Γ P B : V.obj) :=
  ∃ X Y, V.Product V.omegaTwo V.omega X ∧ V.Product P P Y ∧
    V.Rel X Y B (Observation V ζ π Γ V.omega V.empty)

theorem watcher (V : ZFCModel.{0}) (ζ : Formula) (π Γ P : V.obj) :
    ∃ B, Watcher V ζ π Γ P B := by
  obtain ⟨X,x⟩ := V.cartesian V.omegaTwo V.omega
  obtain ⟨Y,y⟩ := V.cartesian P P
  obtain ⟨B,h⟩ := V.relate X Y (push π (push Γ (push V.omega (V.env V.empty))))
    (fun s => Observation V ζ (s 2) (s 3) (s 4) (s 5) (s 0) (s 1)) (by apply observation_def)
  exact ⟨B,X,Y,x,y,h⟩

def ByWitness (E : ZFCModel.{0}) (B F a n : E.obj) :=
  ∃ p q x y, E.mem p F ∧ E.mem q F ∧ x = E.ordered a n ∧ y = E.ordered p q ∧ E.atPair B x y

theorem observe_iff (M : Presentation O) (g : Generic O G) (z : ∀ p ∈ G, V.mem p P)
    (w : Watcher V ζ π Γ P B) (a₀ : V.mem a V.omegaTwo) (n₀ : V.mem n V.omega) :
    let E := extension M g
    let e := checkInclusion M g
    ByWitness E (e.j B) (filterObj M g) (e.j a) (e.j n) ↔ Observed V ζ π Γ a n G := by
  intro E e
  obtain ⟨_,_,u,v,w⟩ := w
  have x₀ := (product_entry u _ _).mpr ⟨a₀,n₀⟩
  have f : Visible e (filterObj M g) G := filter_mem M g
  constructor
  · rintro ⟨p,q,_,_,m,j,rfl,rfl,b⟩
    obtain ⟨p',i,rfl⟩ := (f _).mp m
    obtain ⟨q',r,rfl⟩ := (f _).mp j
    rw [←e.ordered,←e.ordered,e.graph] at b
    obtain ⟨_,_,_,_,y,k,t,h,c,l,d,o⟩ := (w.2 _ _ x₀
      ((product_entry v _ _).mpr ⟨z _ i,z _ r⟩)).mp b
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) t
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) h
    exact ⟨_,i,y,k,_,c,l,d,r,o⟩
  rintro ⟨p,l,x,m,q,j,b,d,r,t⟩
  refine ⟨_,_,_,_,(f _).mpr ⟨_,l,rfl⟩,(f _).mpr ⟨_,r,rfl⟩,e.ordered a n,e.ordered p q,?_⟩
  exact (e.graph _ _ _).mpr ((w.2 _ _ x₀ ((product_entry v _ _).mpr ⟨z _ l,z _ r⟩)).mpr
    ⟨_,_,_,_,_,_,rfl,rfl,j,b,d,t⟩)

end IU13B2.Dyadic.InternalTree.Loom
