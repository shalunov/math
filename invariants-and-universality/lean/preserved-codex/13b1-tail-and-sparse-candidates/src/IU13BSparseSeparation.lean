import IU13BSparseLimits

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g)) (z₀ : Generic (tripleOrder A₀) (s₀.active g A₀))

open IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short

open RealRun Rank
def Separation (sys : System V P L T D φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (A B : (extension M g).obj) :=
  let E := extension M g
  ∃ a Q R, V.mem a V.omegaTwo ∧ V.Cofinality V.omegaOne a ∧
    ∃ s : Cross.Stage V P L T D Q R a, ∃ X Y U H, Mounted s X Y U H ∧
    ∃ j : Inclusion (s.world g) E,
      (∀ z, j.j ((checkInclusion s.site (s.before g)).j z) = (checkInclusion M g).j z) ∧
      ∃ w : Stock (s.world g), ∃ b : Generic (tripleOrder w) (s.active g w),
        let K := s.world g
        Countable K.obj ∧ CH K ∧ FactorTower j w b ∧
        ∃ t C₀ P' X₀ Y₀, (∀ U, K.mem U t ↔ CantorOpen K U) ∧ Generated K (C K) t C₀ ∧
          K.Product (C K) (C K) P' ∧ K.sub X₀ P' ∧ complement K P' X₀ Y₀ ∧
          Sections K (C K) C₀ X₀ ∧ Sections K (C K) C₀ Y₀ ∧
          (∀ x y, real K x → real K y → (E.atPair A (j.j x) (j.j y) ↔ K.atPair X₀ x y)) ∧
          (∀ x y, real K x → real K y → (E.atPair B (j.j x) (j.j y) ↔ K.atPair Y₀ x y)) ∧
          Later s g w b X₀ ∧ Later s g w b Y₀ ∧
          ¬(SigmaTwo K X₀ ∧ SigmaTwo K Y₀) ∧ Routes K X₀ ∧
          Signed s g w b X₀ ∧ Signed s g w b Y₀ ∧
          Limits s g ∧ Channel s g w ∧ LaterCode s g w b X₀ ∧ LaterCode s g w b Y₀ ∧
          Comparison s g w b X₀ ∧ Comparison s g w b Y₀


theorem separation [Countable V.obj] (sys : System V P L T D φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {A B : (extension M g).obj} (v : Findings sys M g A B) : Separation sys M g A B := by
  obtain ⟨a,Q,R,h,cf,s,X,Y,U,H,m,j,k,w,b,c,one,tower,t₀,C₀,P',X₀,Y₀,o,l,p,x,n,sx,sy,
    ax,ay,la,lb,bad,route,ca,cb,endpoints⟩ := v
  exact ⟨a,Q,R,h,cf,s,X,Y,U,H,m,j,k,w,b,c,one,tower,t₀,C₀,P',X₀,Y₀,o,l,p,x,n,sx,sy,
    ax,ay,la,lb,bad,route,ca,cb,limits s g w b m,endpoints⟩

end IU13B1.Sparse
