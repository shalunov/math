import IU13BOWitness

/-! Partial membership rankings. Each value is exactly the set of values
of its children. Uniqueness uses foundation on values in the ambient
universe, without assuming that the relation itself is well founded. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}
variable {X R F x z : Z}

def Rule (X R F x z : Z) :=
  (∀ y ∈ X, pair x y ∈ R → ∃ t ∈ z, pair y t ∈ F) ∧
  (∀ t ∈ z, ∃ y ∈ X, pair x y ∈ R ∧ pair y t ∈ F)

def Partial (M X R F : Z) :=
  ∀ x ∈ X, ∀ z ∈ M, pair x z ∈ F → Rule X R F x z

def ValueAt (M X R x z : Z) :=
  ∃ F ∈ M, Partial M X R F ∧ pair x z ∈ F

def Ranked (M X R x : Z) := ∃ z ∈ M, ValueAt M X R x z

theorem value_unique (P : InternalForcing M) (hx : x ∈ X) (hz : z ∈ M)
    (l : ValueAt M X R x z) {w : Z} (hw : w ∈ M) (r : ValueAt M X R x w) : z = w := by
  induction z using ZFSet.inductionOn generalizing x w with
  | _ z ih =>
    obtain ⟨F,mf,p,h⟩ := l
    obtain ⟨G,mg,q,k⟩ := r
    have a := p x hx z hz h
    have b := q x hx w hw k
    apply ZFSet.ext
    intro t
    constructor
    · intro ht
      obtain ⟨y,hy,e,f⟩ := a.2 t ht
      obtain ⟨u,hu,g⟩ := b.1 y hy e
      have eq := ih t ht hy (P.down hz ht) ⟨F,mf,p,f⟩ (P.down hw hu) ⟨G,mg,q,g⟩
      rwa [eq]
    · intro ht
      obtain ⟨y,hy,e,g⟩ := b.2 t ht
      obtain ⟨u,hu,f⟩ := a.1 y hy e
      have eq := ih u hu hy (P.down hz hu) ⟨F,mf,p,f⟩ (P.down hw ht) ⟨G,mg,q,g⟩
      rwa [← eq]

theorem value_rule (hx : x ∈ X) (hz : z ∈ M)
    (l : ValueAt M X R x z) :
    (∀ y ∈ X, pair x y ∈ R → ∃ t ∈ z, ValueAt M X R y t) ∧
    (∀ t ∈ z, ∃ y ∈ X, pair x y ∈ R ∧ ValueAt M X R y t) := by
  obtain ⟨F,mf,p,h⟩ := l
  have a := p x hx z hz h
  constructor
  · intro y hy e
    obtain ⟨t,ht,f⟩ := a.1 y hy e
    exact ⟨t,ht,F,mf,p,f⟩
  · intro t ht
    obtain ⟨y,hy,e,f⟩ := a.2 t ht
    exact ⟨y,hy,e,F,mf,p,f⟩

namespace Syntax
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A
def rule (X R F x z : Tm) :=
  both (Ab X fun y => implies (member (op x y) R) (Eb z fun t => member (op y t) F))
    (Ab z fun t => Eb X fun y => both (member (op x y) R) (member (op y t) F))

def partialRank (X R F : Tm) := Ab X fun x => allm fun z =>
  implies (member (op x z) F) (rule X R F x z)

def value (X R x z : Tm) := exm fun F =>
  both (partialRank X R F) (member (op x z) F)

def good (X R x : Tm) := exm fun z => value X R x z
def domain : Formula := good (bound 0) (bound 1) (bound 2) 3
def valueRel : Formula := value (bound 0) (bound 1) (bound 3) (bound 2) 4
def graphRel : Formula :=
  (exm fun z => both (value (bound 0) (bound 1) (bound 3) z)
    (equal (bound 2) (op (bound 3) z))) 4

theorem domain_ok : domain.Scoped 3 := by decide
theorem value_ok : valueRel.Scoped 4 := by decide
theorem graph_ok : graphRel.Scoped 4 := by decide
end Syntax

open Membership in
theorem replace_eval (g : Ground) (rep : Replaces g.M) {v : List Z} (hv : Params g.M v)
    (φ : Formula) (k : φ.Scoped (v.length+2)) {D : Z} (md : D ∈ g.M)
    (l : ∀ x ∈ D, ∃! y, y ∈ g.M ∧ φ.eval g.M (x :: y :: v)) :
    ∃ F ∈ g.M, ∀ y ∈ g.M, y ∈ F ↔ ∃ x ∈ D, φ.eval g.M (x :: y :: v) := by
  have p (x) (hx : x ∈ D) (y) (hy : y ∈ g.M) :=
    interpreted g.P g.B (cons (cons hv hy) (g.P.down md hx)) φ k
  have total (x) (hx : x ∈ D) : ∃! y, y ∈ g.M ∧ φ.Realize g.M (x :: y :: v) := by
    obtain ⟨y,⟨hy,w⟩,u⟩ := l x hx
    exact ⟨y,⟨hy,(p x hx y hy).mpr w⟩,fun z hz =>
      u z ⟨hz.1,(p x hx z hz.1).mp hz.2⟩⟩
  obtain ⟨F,mf,h⟩ := rep v hv φ k D md total
  exact ⟨_,mf,fun y hy => (h y hy).trans (exists_congr fun x =>
    and_congr_right fun hx => p x hx y hy)⟩

end IU13B.Outer
