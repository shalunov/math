import IU11122CellEnlargement

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

def CellSlot (V : ZFCModel.{0}) (S b d T f n t : V.obj) :=
  ((¬∃ i, V.mem i T ∧ V.atPair f i n) ∧ t = V.ordered (openPad V) V.empty) ∨
    ∃ i l r w e, V.mem i T ∧ V.atPair f i n ∧ MarkCell V b d i l r ∧
      DoubleEnd V b d i w ∧ t = V.ordered (openPair V l w) e ∧
      (∀ y, V.mem y e ↔ V.mem y S ∧ HalfHit V l r y)

theorem dCellSlot (V : ZFCModel.{0}) (S b d T f n t : Nat) :
    V.D (fun z => CellSlot V (z S) (z b) (z d) (z T) (z f) (z n) (z t)) := by
  unfold CellSlot openPair openPad HalfHit
  repeat' first | apply dMarkCell | apply dDoubleEnd | apply D.atom | apply D.atPair | apply D.both | apply D.either | apply D.iff | apply D.neg | apply D.every | apply D.some | apply lifteq | apply tIndex | apply tOrdered | apply tOne | apply tEmpty

theorem cell_slots (rc : Rays V S c) (cat : OpenCatalog V J) (dy : Dyadic V d)
    (marks : ∀ i, V.mem i T ↔ MaximalMark V S u B.val d i) (f : V.obj) :
    ∃ p g, V.Map p V.omega J ∧ V.Map g V.omega c ∧ ∀ n, V.mem n V.omega →
      CellSlot V S B.val d T f n (V.ordered (V.app p n) (V.app g n)) := by
  obtain ⟨W,prod⟩ := V.cartesian J c
  obtain ⟨z,rel⟩ := V.relate V.omega W (push S (push B.val (push d (push T (V.env f)))))
    (fun z => CellSlot V (z 2) (z 3) (z 4) (z 5) (z 6) (z 0) (z 1))
    (dCellSlot V 5 6 7 8 9 0 1)
  change V.Rel V.omega W z (CellSlot V S B.val d T f) at rel
  obtain ⟨a,ma,sel⟩ := select rel (by
    intro n _
    by_cases h : ∃ i, V.mem i T ∧ V.atPair f i n
    · obtain ⟨i,mi,edge⟩ := h
      obtain ⟨j,k,l,r,y,eq,raw,_⟩ := (marks i).mp mi
      let m : N V := ⟨j,raw.1⟩
      let a : N V := ⟨k,raw.2.1⟩
      have cell := (raw_box_cell_iff (B:=B) (K:=m) (A:=a) dy).mp raw
      obtain ⟨w,hw⟩ := tick_exists (a+(1+1)) (B*dy.width m) (dy.width m)
      obtain ⟨e,me,he⟩ := half_event rc l r
      have lt := box_tick_step (dy.pos m) cell.2.1 hw (double_pos N.one_pos)
      refine ⟨_,(prod _).mpr ⟨_,_,pair_mem_open cat lt,me,rfl⟩,
        .inr ⟨i,l,r,w,e,mi,edge,⟨j,k,eq,raw⟩,?_,rfl,he⟩⟩
      rw [eq]
      exact (doubleEnd_iff (B:=B) (K:=m) (A:=a) dy).mpr hw
    exact ⟨_,(prod _).mpr ⟨_,_,pad_mem cat,empty_measurable_line rc.1,rfl⟩,.inl ⟨h,rfl⟩⟩)
  obtain ⟨p,g,mp,mg,read⟩ := separate_patch_pairs prod ma
  exact ⟨p,g,mp,mg,fun n mn => by rw [← read n mn]; exact sel n mn⟩

theorem cell_slot_read (slot : CellSlot V S b d T f n (V.ordered p e)) :
    ((¬∃ i, V.mem i T ∧ V.atPair f i n) ∧ p = openPad V ∧ e = V.empty) ∨
    ∃ i l r w, V.mem i T ∧ V.atPair f i n ∧ MarkCell V b d i l r ∧
      DoubleEnd V b d i w ∧ p = openPair V l w ∧ HalfEvent V S l r e := by
  rcases slot with ⟨no,t⟩|⟨i,l,r,w,z,mi,edge,cell,ed,t,he⟩
  · exact .inl ⟨no,ordered_inj (M:=V) t⟩
  obtain ⟨ep,rfl⟩ := ordered_inj (M:=V) t
  exact .inr ⟨i,l,r,w,mi,edge,cell,ed,ep,he⟩

theorem pad_zero (len : LengthGraph V J g) (cat : OpenCatalog V J) :
    V.app g (openPad V) = V.empty := by
  rcases len.2 _ (pad_mem cat) with h|⟨l,r,eq,_⟩
  · exact h.2
  exact (tag_neq V (ordered_inj (M:=V) eq).1).elim

end
end IU11122
