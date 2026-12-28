import IU13BRunObstruction

namespace IU13B1.Tail
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b c f i j k χ x y z : V.obj}
variable {E F R L P N D Q p q r d s t u v w n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


open IU13B2.Dyadic.StemCode
variable {O : IU11121.Forcing.Order V.toSets}

def Marked (V : ZFCModel.{0}) (P Q L U E τ p : V.obj) :=
  ∃ q r n, V.mem q Q ∧ V.mem r P ∧ V.atPair L p q ∧
    V.atPair L p r ∧ V.atPair U r n ∧ Belongs V E q n τ

theorem marks (V : ZFCModel.{0}) (P Q L U E τ : V.obj) :
    ∃ B, ∀ p, V.mem p B ↔ V.mem p P ∧ Marked V P Q L U E τ p := by
  obtain ⟨B,m⟩ := V.cut P (push P (push Q (push L (push U (push E (V.env τ))))))
    (fun s => Marked V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 0))
    (by
      unfold Marked
      apply IU16410.ZFCModel.D.some
      apply IU16410.ZFCModel.D.some
      apply IU16410.ZFCModel.D.some
      exact (IU16410.ZFCModel.D.atom V 2 5).both ((IU16410.ZFCModel.D.atom V 1 4).both
        ((IU16410.ZFCModel.D.atPair V 6 3 2).both ((IU16410.ZFCModel.D.atPair V 6 3 1).both
         ((IU16410.ZFCModel.D.atPair V 7 1 0).both (dBelongs V 8 2 0 9))))))
  exact ⟨B,m⟩

theorem membership (N : Presentation O) (g : Generic O G) (P : V.obj)
    (B : (extension N g).obj) :
    ∃ U E τ, ∀ r, V.mem r P →
      ((extension N g).mem ((checkInclusion N g).j r) B ↔
        ∃ q ∈ G, ∃ n, V.atPair U r n ∧ Belongs V E q n τ) := by
  obtain ⟨τ,rfl⟩ := as_name g B
  obtain ⟨U,l,h⟩ := family (x := P) (fun i _ => labels_total V N.carrier i)
  refine ⟨U,N.edges,τ,?_⟩
  intro r m
  change g.mem (check N g r) (g.name τ) ↔ _
  constructor
  · intro b
    obtain ⟨n,y⟩ := h r m
    rw [check_eq N g ⟨U,l,y⟩] at b
    obtain ⟨q,v,t⟩ := (satisfaction N g (.mem 0 1) (push n (V.env τ))).mp b
    exact ⟨q,v,n,y,t⟩
  rintro ⟨q,v,n,y,t⟩
  rw [check_eq N g ⟨U,l,y⟩]
  exact (satisfaction N g (.mem 0 1) (push n (V.env τ))).mpr ⟨q,v,t⟩

end IU13B1.Tail
