import Directed.RootField
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Design
variable {d : Design M} {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}

/-- All numerical cuts, same-side joins, lower decoding and ordered
record alternatives at a specified upper degree. -/
def AtUpper (d : Design M) (J : Real M → M.obj) (F : Obs M) (μ : Real M → Real M → Real M)
    (w₀ : Fn M) (P C B Q R O : Real M) (j : N M) :=
  ∃ T n I D₀ Z, Pool J F μ w₀ P B j R T n I ∧
    degree (join T (Program.readout Z d.bits)) = degree O ∧
    Plans J Q I D₀ n ∧ ∃ ρ : Mixture M, ρ.width = n ∧
      (∀ Y, (∀ i, i < n → d.Good J F R (d.batch I R Y i)) →
        d.Result J F (μ R) P C B T R Y I n (w₀ j) j ρ) ∧
      d.Result J F (μ R) P C B T R Z I n (w₀ j) j ρ ∧
      (∀ i, i < n → ∀ t, inFiber J B (join P R) O (d.retained I R Z i t)) ∧
      d.Listed J P C Q O R Z I D₀ n

def UpperLaw (d : Design M) (J : Real M → M.obj) (F : Obs M) (μ : Real M → Real M → Real M)
    (w₀ : Fn M) (P C B Q : Real M) :=
  ∃ k, AE (fun R => MartinLof P R ∧ ∀ O, TLe (join k (join P R)) O →
    ∀ j, 0 < j → d.AtUpper J F μ w₀ P C B Q R O j)

/-- Only cofinality of the original observation lists is needed, even
with the exceptional set depending on j. The output bound precedes R,
the specified upper degree and all internal precision indices. -/
theorem upper_law (ad : AD M) (g : DegreeMap J) (q : Coded F)
    (f : ∀ x y, degree x = degree y → Same (F x) (F y))
    (s : Sampler μ) (w : Inside w₀)
    (h : High J P C) (p : TLe C B)
    (low : ∀ X, TLe B X → ∃ U V, lowerPlan J Q X U V)
    (st : ∀ X, TLe B X → StableLabel J X ∧ StableAt F X)
    (a : ∀ X R, TLe B X → Root J P X R → d.Alphabet X R ∧ d.Marginals X R)
    (u : Available J F μ w₀ P B) :
    d.UpperLaw J F μ w₀ P C B Q := by
  obtain ⟨k,e⟩ := d.diagonal ad g q f s w low st (fun X R l r => (a X R l r).2) u
  refine ⟨k,e.mono ?_⟩
  rintro R ⟨r,b⟩
  refine ⟨r,?_⟩
  intro O v j z
  obtain ⟨T,n,I,D₀,Z,c,t,m⟩ := b O v j z
  exact ⟨T,n,I,D₀,Z,c,t,resolve_position ad g h p r low (fun X R l r => (a X R l r).1) c t m⟩

/-- The root field has a concrete kernel and constant width one, with
no input list or coverage hypothesis. -/
theorem root_law (ad : AD M) (g : DegreeMap J) (law : imageLaw J P)
    (h : High J P C) (p : TLe C B)
    (low : ∀ X, TLe B X → ∃ U V, lowerPlan J Q X U V)
    (st : ∀ X, TLe B X → StableLabel J X)
    (a : ∀ X R, TLe B X → Root J P X R → d.Alphabet X R ∧ d.Marginals X R) :
    d.UpperLaw J (rootField J P) (fun R _ => R) (fun _ => 1) P C B Q :=
  upper_law ad g (root_coded g P) (fun x y e => root_same (g.2.2 x y e) P)
    (fun r _ => r) (inside_const 1) h p low (fun X l => ⟨st X l,root_stable (st X l) P⟩)
    a (root_available ad g law B)
end Design

end Directed
