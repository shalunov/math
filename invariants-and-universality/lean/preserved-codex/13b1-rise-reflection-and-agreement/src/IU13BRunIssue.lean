import IU13BRunLists
import RiseFactorTower

namespace IU13B1.RealRun
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b c f i j k χ x y z : V.obj}
variable {E F R L P N D Q p q r d s t u v w n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000


open Rank IU13B2.Dyadic.FirstTrace

/-- A specific restricted relation in an intermediate stage has both
signed Borel traces on its actual first assignment, but at least one
of the two signs has no open-matrix definition there. -/
def Issue {K E : ZFCModel.{0}} (j : Inclusion K E)
    (A D B Z β : E.obj) (w : Stock K) {G : Set K.obj}
    (g : Generic (tripleOrder w) G) :=
  let b := factor_first g
  CH K ∧ Countable K.obj ∧ RowsAt j Z β ∧ FactorTower j w g ∧
  ∃ T C₀ P X Y, (∀ U, K.mem U T ↔ CantorOpen K U) ∧ Generated K (C K) T C₀ ∧
    K.Product (C K) (C K) P ∧ K.sub X P ∧ complement K P X Y ∧
    Sections K (C K) C₀ X ∧ Sections K (C K) C₀ Y ∧
    (∀ x y, real K x → real K y → (E.atPair A (j.j x) (j.j y) ↔ K.atPair X x y)) ∧
    (∀ x y, real K x → real K y → (E.atPair D (j.j x) (j.j y) ↔ K.atPair Y x y)) ∧
    (∃ U V, E.mem U B ∧ E.mem V B ∧ complement E (C E) U V ∧
      ∀ x y, (Ext b).atPair (IU13B2.Dyadic.F b) (ck b x) (ck b y) →
        (E.mem (j.j x) U ↔ K.atPair X x y) ∧ (E.mem (j.j x) V ↔ K.atPair Y x y)) ∧
    ¬(SigmaTwo K X ∧ SigmaTwo K Y)

theorem failure {K E : ZFCModel.{0}} {j : Inclusion K E}
    {A D B Z β P h : E.obj} {B₀ f₀ h₀ ν₀ : K.obj} {w : Stock K} {G : Set K.obj}
    (g : Generic (tripleOrder w) G)
    (c : Countable K.obj) (hc : CH K) (tow : FactorTower j w g) (rows : RowsAt j Z β)
    (col : SyntaxTree.Columns E (j.j h₀) A h)
    (a : K.Rel (C K) (C K) B₀ (fun x y => E.atPair A (j.j x) (j.j y)))
    (u : ∀ x, K.mem x (C K) → j.j (K.app f₀ x) = E.app h (j.j x))
    (prod : E.Product (C E) (C E) P) (neg : complement E P A D)
    (trace : JointTrace E B A D) (p : Pairing K h₀) (n : Numbering K ν₀)
    (bad : ¬((∃ i, FitsStage E E.omega Z (j.j h₀) (j.j ν₀) A β i) ∧
      ∃ l, FitsStage E E.omega Z (j.j h₀) (j.j ν₀) D β l)) :
    Issue j A D B Z β w g := by
  obtain ⟨T,B',t,s⟩ := cantor_events K
  obtain ⟨P',p'⟩ := K.cartesian (C K) (C K)
  obtain ⟨Y,d⟩ := K.cut P' (K.env B₀) (fun r => ¬K.mem (r 0) (r 1)) (by int16410)
  change complement K P' B₀ Y at d
  have agree (x y) (m : real K x) (l : real K y) : E.atPair A (j.j x) (j.j y) ↔ K.atPair B₀ x y :=
    (a.2 _ _ m l).symm
  have opposite (x y) (m : real K x) (l : real K y) : E.atPair D (j.j x) (j.j y) ↔ K.atPair Y x y :=
    Short.old_complement j p' prod d neg agree m l
  have sec := SyntaxTree.restriction j t s p col a u
  refine ⟨hc,c,rows,tow,T,B',P',B₀,Y,fun _ => t _,s,p',fun _ i => (p' _).mpr (a.1 _ i),d,
    sec,Short.sections_neg s p' sec d,agree,opposite,?_,fun b =>
      bad ⟨stage_code j n p rows agree b.1,stage_code j n p rows opposite b.2⟩⟩
  obtain ⟨_,early,_,_,N,edge,k,later,_,_⟩ := tow
  obtain ⟨U,V,m,l,q,b⟩ := trace K w N edge _ (factor_first g) _ (factor_second g) k
  refine ⟨U,V,m,l,q,?_⟩
  intro x y v
  obtain ⟨z,i,f⟩ := (f_bit (factor_first g) x y).mp v
  obtain ⟨hx,hy⟩ := inputs ((factor_first g).valid _ i) f
  have eq (x) : (Successor.through (factor_first g)
      (Successor.later (secondPresentation w edge (factor_first g)) (factor_second g) k)).j x =
      j.j x := (later _).trans (early _)
  have l' := b _ _ v
  rw [eq x,eq y] at l'
  exact ⟨l'.1.trans (agree _ _ hx hy),l'.2.trans (opposite _ _ hx hy)⟩

open Rank IU13B2.Dyadic.FirstTrace

def Defect (sys : System V P L T D φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (A D' B : (extension M g).obj) :=
  let E := extension M g
  let v := checkInclusion M g
  ∃ Z S, output E E.omegaTwo E.omegaOne E.omega Z ∧
    (∀ x, real E x → ∃ α, E.mem α E.omegaTwo ∧ Occurs E Z α x) ∧ Stationary E S ∧
    ∃ a, V.mem a V.omegaTwo ∧ V.Cofinality V.omegaOne a ∧ E.mem (v.j a) S ∧
    ∃ Q R, ∃ s : Cross.Stage V P L T D Q R a, ∃ X Y U H, Mounted s X Y U H ∧
      ∃ j : Inclusion (s.world g) E,
        (∀ z, j.j ((checkInclusion s.site (s.before g)).j z) = v.j z) ∧
        ∃ w : Stock (s.world g), ∃ b : Generic (tripleOrder w) (s.active g w),
          Issue j A D' B Z (v.j a) w b

end IU13B1.RealRun
