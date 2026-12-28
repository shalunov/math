import IU13BRunLater

namespace IU13B1.RealRun
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b c f i j k χ x y z : V.obj}
variable {E F R L P N D Q p q r d s t u v w n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000


open IU13B2.Dyadic.FirstTrace TraceName

def Routes (V : ZFCModel.{0}) (X : V.obj) :=
  (∃ P L T D φ ψ, System V P L T D φ ψ) ∧
    ((∀ P L T D φ ψ (sys : System V P L T D φ ψ), ¬AtOne sys X) ∨
      ∃ P L T D φ ψ, ∃ sys : System V P L T D φ ψ, AtOne sys X ∧ Rogue sys X)

def Rupture (sys : System V P L T D φ ψ)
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
          ¬(SigmaTwo K X₀ ∧ SigmaTwo K Y₀) ∧ Routes K X₀

theorem separate (sys : System V P L T D φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {t A D' B : (extension M g).obj}
    (top : ∀ U, (extension M g).mem U t ↔ CantorOpen (extension M g) U)
    (σ : Generated (extension M g) (C (extension M g)) t B)
    (d : Defect sys M g A D' B) : Rupture sys M g A D' := by
  obtain ⟨_,_,_,_,_,a,h,cf,_,Q,R,s,X,Y,U,H,m,j,k,w,b,z⟩ := d
  obtain ⟨one,c,_,tower,t₀,C₀,P',X₀,Y₀,o,l,p,x,n,sx,sy,ax,ay,⟨_,_,e,f,_,v⟩,bad⟩ := z
  have la := later sys hc M g top σ e cf s j k w b (X := X₀) fun i r a => (v i r a).1
  have lb := later sys hc M g top σ f cf s j k w b (X := Y₀) fun i r a => (v i r a).2
  refine ⟨a,Q,R,h,cf,s,X,Y,U,H,m,j,k,w,b,c,one,tower,t₀,C₀,P',X₀,Y₀,o,l,p,x,n,sx,sy,ax,ay,
    la,lb,bad,system (s.world g),?_⟩
  apply or_iff_not_imp_right.mpr
  intro no _ _ _ _ _ _ r y
  exact no ⟨_,_,_,_,_,_,r,y,local_reports r o l p sx n bad y⟩

end IU13B1.RealRun
