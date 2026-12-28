import IU13BRunBetween

namespace IU13B1.RealRun
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b c f i j k χ x y z : V.obj}
variable {E F R L P N D Q p q r d s t u v w n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000


open IU13B2.Dyadic.FirstTrace

def Later (s : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s.it.orderOn) G)
    (A : Stock (s.world g)) (z : Generic (tripleOrder A) (s.active g A))
    (X : (s.world g).obj) :=
  let b := factor_first z
  ∃ d, V.mem a d ∧ V.mem d V.omegaTwo ∧ V.Cofinality V.omegaOne d ∧
    ∃ J, ∃ t : Cut V P d J,
      ∃ h : Generic (internalOrder (cut_order s.it.orderOn t)) (segment V G J),
        let O := Cross.graph (cut_order s.it.orderOn t)
        let K := extension O h
        ∃ u : Inclusion (s.world g) K, CH K ∧
          (∀ x, u.j ((checkInclusion s.site (s.before g)).j x) = (checkInclusion O h).j x) ∧
          FactorTower u A z ∧
          ∃ T B W, (∀ r, K.mem r T ↔ CantorOpen K r) ∧ Generated K (C K) T B ∧ K.mem W B ∧
            ∀ x y, (Ext b).atPair (IU13B2.Dyadic.F b) (ck b x) (ck b y) →
              (K.mem (u.j x) W ↔ (s.world g).atPair X x y)

theorem later (sys : System V P L T D φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {B T' W : (extension M g).obj}
    (top : ∀ U, (extension M g).mem U T' ↔ CantorOpen (extension M g) U)
    (σ : Generated (extension M g) (C (extension M g)) T' B)
    (event : (extension M g).mem W B)
    (cf : V.Cofinality V.omegaOne a) (s : Cross.Stage V P L T D Q R a)
    (j : Inclusion (s.world g) (extension M g))
    (k : ∀ x, j.j ((checkInclusion s.site (s.before g)).j x) = (checkInclusion M g).j x)
    (A : Stock (s.world g)) (z : Generic (tripleOrder A) (s.active g A))
    {X : (s.world g).obj}
    (trace : ∀ x y, (Ext (factor_first z)).atPair (IU13B2.Dyadic.F (factor_first z))
      (ck (factor_first z) x) (ck (factor_first z) y) →
      ((extension M g).mem (j.j x) W ↔ (s.world g).atPair X x y)) : Later s g A z X := by
  obtain ⟨d,i,d₀,cf',J,t,h,l,r,ch,_,T',B',W',u',σ',w',read⟩ :=
    bounded_event sys hc M g top σ event s.here cf s.left s.site (s.before g) j k
  let O := Cross.graph (cut_order sys.iter.orderOn t)
  have o := ord_mem V.laws.omegaTwo_spec.1.1 d₀
  have sub : V.sub (V.succ a) d := fun x hx =>
    ((V.mem_succ _ _).mp hx).elim (o.1 _ i _) (fun q => q.symm ▸ i)
  obtain ⟨u,m,_,eval⟩ := below_compose O h s.site (s.before g) (segment_twice s.left t (o.1 _ i)).symm
  obtain ⟨F,visible,_⟩ := segment_object O h R
  rw [segment_twice s.right t sub] at visible
  obtain ⟨_,present⟩ := between s g A (checkInclusion O h) u eval visible
  refine ⟨d,i,d₀,cf',J,t,h,u,ch,m,factor_tower A z present,T',B',W',u',σ',w',?_⟩
  intro x y b
  obtain ⟨p,hp,edge⟩ := (f_bit (factor_first z) _ _).mp b
  have hx := (IU13B2.Dyadic.inputs ((factor_first z).valid p hp) edge).1
  have c := read _ (real_image u hx)
  rw [commute_real _ _ _ j l u k r m x hx] at c
  exact c.symm.trans (trace _ _ b)

end IU13B1.RealRun
