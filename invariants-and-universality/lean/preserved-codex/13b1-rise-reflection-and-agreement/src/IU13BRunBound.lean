import IU13BRunRecover

namespace IU13B1.RealRun
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b c f i j k χ x y z : V.obj}
variable {E F R L P N D Q p q r d s t u v w n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000


/-- Recover a genuine Borel set at an intermediate cut strictly above
the given cut. Its trace agrees simultaneously for all the old reals,
including those outside a prescribed countable exceptional domain. -/
theorem bounded_event (sys : System V P L T D φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {B T' W : (extension M g).obj}
    (top : ∀ U, (extension M g).mem U T' ↔ CantorOpen (extension M g) U)
    (s : Generated (extension M g) (C (extension M g)) T' B)
    (event : (extension M g).mem W B)
    (a₀ : V.mem a V.omegaTwo) (cf : V.Cofinality V.omegaOne a) (c : Cut V P a Q)
    (N : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (h : Generic (internalOrder (cut_order sys.iter.orderOn c)) (segment V G Q))
    (j : Inclusion (extension N h) (extension M g))
    (k : ∀ z, j.j ((checkInclusion N h).j z) = (checkInclusion M g).j z) :
    let E := extension M g
    let v := checkInclusion M g
    ∃ b, V.mem a b ∧ V.mem b V.omegaTwo ∧ V.Cofinality V.omegaOne b ∧
      ∃ R, ∃ t : Cut V P b R,
        ∃ z : Generic (internalOrder (cut_order sys.iter.orderOn t)) (segment V G R),
          let O := Cross.graph (cut_order sys.iter.orderOn t)
          let J := extension O z
          ∃ l : Inclusion J E, (∀ x, l.j ((checkInclusion O z).j x) = v.j x) ∧ CH J ∧
            (∀ x, real (extension N h) x → ∃ y, real J y ∧ l.j y = j.j x) ∧
            ∃ t' B' U, (∀ V, J.mem V t' ↔ CantorOpen J V) ∧ Generated J (C J) t' B' ∧
              J.mem U B' ∧ ∀ x, real J x → (E.mem (l.j x) W ↔ J.mem x U) := by
  intro E v
  obtain ⟨Z,S,H,r,δ,_,u,p,_,d,code,occ,w,Y,R,U,y₀,r₀,m,l⟩ := reflect_event sys hc M g top s event
  have two := full_omega_two sys hc M g
  have i : E.mem (v.j a) E.omegaTwo := two ▸ (v.mem _ _).mpr a₀
  have old := all_rows sys M g y₀ r₀ a₀ cf c N h j k m l two
  obtain ⟨η,t,j₀,j₁⟩ := reach d i
  obtain ⟨β,b₀,o⟩ := u.large η t
  have ord := E.laws.omegaTwo_spec.1.1.2.1 _ (u.1 _ b₀)
  have lt := ord _ o _ j₁
  obtain ⟨b,q,cf',rfl,R',c',z,l',n,hc',rows⟩ := w β b₀
  obtain ⟨r',_,e⟩ := (rows _).mp (occ _ b₀ (ord _ o _ j₀))
  rw [←e] at code
  refine ⟨b,(v.mem _ _).mp lt,q,cf',R',c',z,l',n,hc',?_,recover _ _ l' n p code⟩
  intro x x₀
  exact (rows _).mp (((old _).mpr ⟨_,x₀,rfl⟩).later (u.1 _ b₀) lt)

end IU13B1.RealRun
