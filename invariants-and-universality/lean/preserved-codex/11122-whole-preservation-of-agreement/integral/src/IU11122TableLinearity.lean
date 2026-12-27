import IU11122SectionMatrix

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

variable {δ ξ : V.obj}

def Splits (V : ZFCModel.{0}) (u v w : V.obj) :=
  Disjoint V.toSets u v ∧ UnionOf V.toSets u v w

theorem dSplits (V : ZFCModel.{0}) (u v w : Nat) :
    V.D (fun z => Splits V (z u) (z v) (z w)) := by
  unfold Splits IU11121.Disjoint UnionOf
  int16410

theorem pieces_split (i : Intersection V.toSets t e a) (u : Diff V.toSets t e d) :
    Splits V a d t :=
  ⟨fun z m n => ((u z).mp n).2 ((i z).mp m).2,pieces_union i u⟩

theorem split_events (sig : Sigma V.toSets S c) (mu : V.mem u c) (mx : V.mem x c) :
    ∃ i d, V.mem i c ∧ V.mem d c ∧ Intersection V.toSets u x i ∧ Diff V.toSets u x d := by
  obtain ⟨i,hi⟩ := intersection V.laws u x
  obtain ⟨d,hd⟩ := difference V.laws u x
  exact ⟨i,d,cap_event V.laws sig mu mx hi,sig.2.2.1 _ _ _ mu mx hd,hi,hd⟩

theorem splits_mask {F : V.obj → Prop} (sp : Splits V u v w)
    (cap : ∀ z, V.mem z i ↔ V.mem z u ∧ F z)
    (cap' : ∀ z, V.mem z j ↔ V.mem z v ∧ F z)
    (cap'' : ∀ z, V.mem z k ↔ V.mem z w ∧ F z) : Splits V i j k := by
  refine ⟨fun z m n => sp.1 _ ((cap z).mp m).1 ((cap' z).mp n).1,?_⟩
  intro z
  rw [cap'',cap,cap',sp.2]
  tauto

def FeeLinear (V : ZFCModel.{0}) (c δ e : V.obj) :=
  ∀ u v w r i j k, V.mem u c → V.mem v c → V.mem w c → V.mem r δ → Splits V u v w →
    Entry V e u r i → Entry V e v r j → Entry V e w r k → Add V.toSets i j k

theorem dFeeLinear (V : ZFCModel.{0}) (c δ e : Nat) :
    V.D (fun z => FeeLinear V (z c) (z δ) (z e)) := by
  unfold FeeLinear
  repeat' first | apply dEntry | apply dSplits | apply dAdd | apply D.every | apply D.imp | apply D.atom

theorem FeeLinear.added (lin : FeeLinear V c δ e) (te : FeeTable V c δ e)
    (mu : V.mem u c) (mv : V.mem v c) (mw : V.mem w c) (mr : V.mem r δ)
    (sp : Splits V u v w) :
    Add V.toSets (fee V e u r) (fee V e v r) (fee V e w r) :=
  lin u v w r _ _ _ mu mv mw mr sp (te.entry mu mr) (te.entry mv mr) (te.entry mw mr)

theorem fee_linear_of (te : FeeTable V c δ e)
    (add : ∀ u v w r, V.mem u c → V.mem v c → V.mem w c → V.mem r δ → Splits V u v w →
      Add V.toSets (fee V e u r) (fee V e v r) (fee V e w r)) : FeeLinear V c δ e := by
  intro u v w r i j k mu mv mw mr sp h g k'
  rw [← te.eq h,← te.eq g,← te.eq k']
  exact add u v w r mu mv mw mr sp

theorem FeeLinear.empty (lin : FeeLinear V c δ e) (te : FeeTable V c δ e)
    (sig : Sigma V.toSets S c) (mr : V.mem r δ) : fee V e V.empty r = V.empty := by
  have em := empty_measurable_line sig
  have cu := te.cut em mr
  have sp : Splits V V.empty V.empty V.empty :=
    ⟨fun _ h => (V.laws.empty_spec _ h).elim, fun _ => ⟨Or.inl,fun m => m.elim id id⟩⟩
  exact cut_add_cancel_left cu cu (zero_cut _) cu (lin.added te em em em mr sp)
    (.inr (.inl ⟨rfl,rfl⟩))

end
end IU11122
