import IU11122SignedSpanBounds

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

/-- Literal length on the existing catalog. Only the empty tag has
the explicit zero branch. -/
def OpenLength (V : ZFCModel.{0}) (i w : V.obj) :=
  (i = openPad V ∧ w = V.empty) ∨
    ∃ l r, i = openPair V l r ∧ LessQ V l r ∧ Span V l r w

theorem dOpenLength (V : ZFCModel.{0}) (i w : Nat) :
    V.D (fun z => OpenLength V (z i) (z w)) := by
  unfold OpenLength openPad openPair
  repeat' first | apply dSpan | apply dLessQ | apply D.some | apply D.both | apply D.either |
    apply lifteq | apply tIndex | apply tOrdered | apply tOne | apply tEmpty

theorem open_length_cut (h : OpenLength V i w) : Cut V.toSets w := by
  rcases h with ⟨_,rfl⟩|⟨_,_,_,_,a,b,c,d,k,hb,hd,_,wt⟩
  · exact zero_cut _
  exact weight_cut (times_pos hb hd) wt

def LengthGraph (V : ZFCModel.{0}) (J g : V.obj) :=
  (∃ T, V.Map g J T) ∧ ∀ i, V.mem i J → OpenLength V i (V.app g i)

theorem length_graph (cat : OpenCatalog V J) : ∃ g, LengthGraph V J g := by
  obtain ⟨T,ct⟩ := all_cuts V
  obtain ⟨R,rel⟩ := V.relate J T (V.env J)
    (fun z => OpenLength V (z 0) (z 1)) (dOpenLength V 0 1)
  obtain ⟨g,mg,hg⟩ := select rel (by
    intro i mi
    rcases (cat i).mp mi with rfl|⟨l,r,rfl,lt⟩
    · exact ⟨_,(ct _).mpr (zero_cut _),.inl ⟨rfl,rfl⟩⟩
    obtain ⟨w,h⟩ := span_exists lt
    have len : OpenLength V (openPair V l r) w := .inr ⟨l,r,rfl,lt,h⟩
    exact ⟨w,(ct _).mpr (open_length_cut len),len⟩)
  exact ⟨g,⟨_,mg⟩,hg⟩

theorem charge_le_length (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (law : SignedRayLaw V S c η) (me : V.mem e c) (dec : OpenDecode V S i e)
    (len : OpenLength V i w) : V.sub (V.app η e) w := by
  rcases len with ⟨rfl,rfl⟩|⟨l,r,rfl,lt,a,b,f,d,k,hb,hd,side,wt⟩
  · rw [decode_pad_iff.mp dec,law.1.2.2.2.1]
    exact fun _ h => h
  obtain ⟨j,wm,_,hi⟩ := branch_charge hs law lt me dec hb hd side
  apply weight_cross_bound (times_pos (pos_den a hb) (pos_den f hd)) (times_pos hb hd) wm wt
  calc
    _ = j*(b*d)*(1+1) := by ring
    _ ≤ k*((b+a)*(d+f))*(1+1) := mul_le_mul_of_nonneg_right hi (N.nonneg _)
    _ ≤ k*((b+a)*(d+f))*(1+1)+k*((b+a)*(d+f))*(1+1) :=
      le_add_of_nonneg_right (N.nonneg _)
    _ = _ := by unfold denomQ; ring

/-- Internally accumulated, possibly unbounded, prefix lengths.
No finiteness of the infinite sum is used. -/
theorem length_totals (len : LengthGraph V J g) (mp : V.Map p V.omega J) :
    ∃ s, Totals V g p s := by
  obtain ⟨T,cuts⟩ := all_cuts V
  obtain ⟨U,prod⟩ := V.cartesian V.omega T
  obtain ⟨_,mg⟩ := len.1
  obtain ⟨R,hR⟩ := V.relate U T (push g (V.env p))
    (fun z => Accumulate V (z 2) (z 3) (z 0) (z 1)) (dAcc V 5 6 0 1)
  obtain ⟨f,mf,sel⟩ := select hR (by
    intro i hi
    obtain ⟨n,w,mn,mw,eq⟩ := (prod i).mp hi
    have row := mp.2 n mn
    obtain ⟨t,ct,ad⟩ := add_exists ((cuts w).mp mw) (open_length_cut (len.2 _ row.1))
    exact ⟨t,(cuts _).mpr ct,n,w,_,_,eq,row.2,(mg.2 _ row.1).2,ad⟩)
  obtain ⟨s,ms,start,step⟩ := indexed_step (V := V) prod mf ((cuts _).mpr (zero_cut V))
  refine ⟨s,⟨T,ms⟩,start,?_⟩
  intro n mn
  have mw := (ms.2 _ mn).1
  refine ⟨(cuts _).mp mw,?_⟩
  have rule : Accumulate V g p (V.ordered n (V.app s n)) (V.app f (V.ordered n (V.app s n))) :=
    sel _ ((prod _).mpr ⟨n,_,mn,mw,rfl⟩)
  obtain ⟨i,v,a,y,eq,ea,ny,ad⟩ := rule
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  rw [step _ mn,map_at mp ea,map_at mg ny]
  exact ad

end
end IU11122
