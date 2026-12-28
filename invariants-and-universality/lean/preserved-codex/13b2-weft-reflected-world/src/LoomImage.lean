import LoomObserved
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

theorem image_step {M : ZFCModel.{0}} (e₁ : Inclusion E M)
    {W' : Stock E} {Z : Set E.obj} (g : Generic (tripleOrder W') Z)
    (i₀ : Inclusion (Ext (factor_first g)) M)
    (l : ∀ u, i₀.j (ck (factor_first g) u) = e₁.j u)
    {r : M.obj} (w : FromStems i₀ (secondFilter g) r) (k n : E.obj) :
    (∃ v ∈ Z, MarkStem E k v n) ↔ ∃ x, M.mem x r ∧ M.atPair (e₁.j k) x (e₁.j n) := by
  constructor
  · rintro ⟨_,b,p,s,H,x,rfl,m,u⟩
    exact ⟨_,(exposes g i₀ l w _).mpr ⟨_,_,_,b,(e₁.mem _ _).mpr m⟩,(e₁.graph _ _ _).mpr u⟩
  rintro ⟨x,b,u⟩
  obtain ⟨_,_,_,m,t⟩ := (exposes g i₀ l w x).mp b
  obtain ⟨_,y,rfl⟩ := (e₁.members _ _).mp t
  exact ⟨_,m,_,_,_,_,rfl,y,(e₁.graph _ _ _).mp u⟩

def Trimmed (V : ZFCModel.{0}) (f r t : V.obj) :=
  ∀ n, V.mem n t ↔ V.mem n V.omega ∧ ∃ x, V.mem x r ∧ V.atPair f x n

theorem trim (b : Numbering V B f) (j : Captures V f r t) (v : Trimmed V f r u) :
    Captures V f r u := by
  intro z
  constructor
  · intro w
    obtain ⟨n,a,_⟩ := (j _).mp w
    exact ⟨_,a,(v _).mpr ⟨(pair_domain b.2.1 a).2,z,w,a⟩⟩
  rintro ⟨n,a,y⟩
  obtain ⟨_,x,m,l⟩ := (v _).mp y
  have eq := b.2.2 _ _ (pair_domain b.2.1 a).1 (pair_domain b.2.1 l).1
    ((map_at b.2.1 a).trans (map_at b.2.1 l).symm)
  exact eq.symm ▸ m

theorem literal_stem (sys : System V P L T D₀ φ ψ)
    (l : Grid V π) (v : Workbook V φ θ P L π k Γ)
    (c : Encodes θ Printed) (d : Encodes ζ Rise.Light)
    (s : Cross.Stage V P L T D₀ Q R a) {A₀ A₁ : V.obj} (m : Mounted s Y X A₀ A₁)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {D t : (extension M g).obj} (h : Obtained s M g k D t) :
    let E := extension M g
    let e := checkInclusion M g
    ∃ r, Captures E (e.j k) r t ∧ ∀ n, V.mem n V.omega →
      (Observed V ζ π Γ a n G ↔ ∃ x, E.mem x r ∧ E.atPair (e.j k) x (e.j n)) := by
  intro E e
  obtain ⟨j,A,z,i,r,y,_,_,w,f,_,p⟩ := h
  refine ⟨_,p,?_⟩
  intro n u
  apply (signals_here sys l v c d s m g A u).trans
  have r₀ := image_step j z i w f ((checkInclusion s.site (s.before g)).j k)
    ((checkInclusion s.site (s.before g)).j n)
  rw [y,y] at r₀
  exact r₀

end IU13B2.Dyadic.InternalTree.Loom
