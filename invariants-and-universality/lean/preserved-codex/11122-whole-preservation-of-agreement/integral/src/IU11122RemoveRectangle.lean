import IU11122TableLinearity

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

variable {δ α : V.obj}

def RemoveRect (V : ZFCModel.{0}) (c δ e f x y : V.obj) :=
  ∀ u v i d w, V.mem u c → V.mem v δ → Intersection V.toSets u x i →
    Diff V.toSets u x d → Diff V.toSets v y w →
    Add V.toSets (fee V e i w) (fee V e d v) (fee V f u v)

theorem remove_table (sig : Sigma V.toSets S c) (sy : Sigma V.toSets Y δ)
    (mx : V.mem x c) (my : V.mem y δ) (te : FeeTable V c δ e) :
    ∃ f, FeeTable V c δ f ∧ RemoveRect V c δ e f x y := by
  obtain ⟨A,pr⟩ := V.cartesian c δ
  obtain ⟨B,cut⟩ := all_cuts V
  obtain ⟨r,rel⟩ := V.relate A B (push e (push x (V.env y)))
    (fun z => ∃ u v i d w p q, z 0 = V.ordered u v ∧ Intersection V.toSets u (z 3) i ∧
      Diff V.toSets u (z 3) d ∧ Diff V.toSets v (z 4) w ∧ Entry V (z 2) i w p ∧
      Entry V (z 2) d v q ∧ Add V.toSets p q (z 1)) (by
        unfold Intersection Diff
        repeat' first | apply dEntry | apply dAdd | apply D.orderedEq | apply D.some | apply D.every | apply D.atom | apply D.both | apply D.iff | apply D.neg)
  change V.Rel A B r (fun k z => ∃ u v i d w p q, k=V.ordered u v ∧
    Intersection V.toSets u x i ∧ Diff V.toSets u x d ∧ Diff V.toSets v y w ∧
    Entry V e i w p ∧ Entry V e d v q ∧ Add V.toSets p q z) at rel
  obtain ⟨f,mf,sel⟩ := select rel (by
    intro z mz
    obtain ⟨u,v,mu,mv,rfl⟩ := (pr _).mp mz
    obtain ⟨i,d,mi,md,cap,df⟩ := split_events sig mu mx
    obtain ⟨w,dw⟩ := difference V.laws v y
    have mw := sy.2.2.1 _ _ _ mv my dw
    obtain ⟨t,ct,add⟩ := add_exists (te.cut mi mw) (te.cut md mv)
    exact ⟨_,(cut _).mpr ct,u,v,i,d,w,_,_,rfl,cap,df,dw,te.entry mi mw,te.entry md mv,add⟩)
  refine ⟨f,⟨A,B,pr,cut,mf⟩,?_⟩
  intro u v i d w mu mv cap df dw
  obtain ⟨u',v',i',d',w',p,q,eq,hu,hv,hw,ep,eq',add⟩ :=
    sel _ ((pr _).mpr ⟨_,_,mu,mv,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
  obtain rfl : i=i' := V.laws.ext _ _ fun z => (cap z).trans (hu z).symm
  obtain rfl : d=d' := V.laws.ext _ _ fun z => (df z).trans (hv z).symm
  obtain rfl : w=w' := V.laws.ext _ _ fun z => (dw z).trans (hw z).symm
  rw [te.eq ep,te.eq eq']
  exact add

theorem RemoveRect.linear (rm : RemoveRect V c δ e f x y)
    (te : FeeTable V c δ e) (tf : FeeTable V c δ f) (lin : FeeLinear V c δ e)
    (sig : Sigma V.toSets S c) (sy : Sigma V.toSets Y δ)
    (mx : V.mem x c) (my : V.mem y δ) : FeeLinear V c δ f := by
  apply fee_linear_of tf
  intro u v w r mu mv mw mr sp
  obtain ⟨i,i',mi,mi',ci,di⟩ := split_events sig mu mx
  obtain ⟨j,j',mj,mj',cj,dj⟩ := split_events sig mv mx
  obtain ⟨k,k',mk,mk',ck,dk⟩ := split_events sig mw mx
  obtain ⟨l,dl⟩ := difference V.laws r y
  have ml := sy.2.2.1 _ _ _ mr my dl
  have s := lin.added te mi mj mk ml (splits_mask sp ci cj ck)
  have t := lin.added te mi' mj' mk' mr (splits_mask sp di dj dk)
  exact charge_exchange (te.cut mi ml) (te.cut mj ml) (te.cut mi' mr) (te.cut mj' mr)
    (te.cut mk ml) (te.cut mk' mr) (tf.cut mw mr) (tf.cut mu mr) (tf.cut mv mr)
    s t (rm _ _ _ _ _ mw mr ck dk dl) (rm _ _ _ _ _ mu mr ci di dl)
    (rm _ _ _ _ _ mv mr cj dj dl)

theorem RemoveRect.transpose (rm : RemoveRect V c δ e f x y)
    (te : FeeTable V c δ e) (tf : FeeTable V c δ f) (lin : FeeLinear V c δ e)
    (tg : FeeTable V δ c g) (th : FeeTable V δ c h) (lin' : FeeLinear V δ c g)
    (eg : InverseTable V c δ e g) (fh : InverseTable V c δ f h)
    (sig : Sigma V.toSets S c) (sy : Sigma V.toSets Y δ)
    (mx : V.mem x c) (my : V.mem y δ) : RemoveRect V δ c g h y x := by
  intro v u j w d mv mu cj dw dd
  obtain ⟨i,ci⟩ := intersection V.laws u x
  have mi := cap_event V.laws sig mu mx ci
  have mj := cap_event V.laws sy mv my cj
  have md := sig.2.2.1 _ _ _ mu mx dd
  have mw := sy.2.2.1 _ _ _ mv my dw
  have r := lin'.added tg mj mw mv md (pieces_split cj dw)
  rw [eg.eq te tg md mj,eg.eq te tg md mw,eg.eq te tg md mv] at r
  rw [eg.eq te tg md mj,eg.eq te tg mu mw,fh.eq tf th mu mv]
  exact charge_exchange (zero_cut _) (te.cut mi mw) (te.cut md mj) (te.cut md mw)
    (te.cut mi mw) (te.cut md mv) (tf.cut mu mv) (te.cut md mj) (te.cut mu mw)
    (.inl ⟨rfl,rfl⟩) r (rm _ _ _ _ _ mu mv ci dd dw)
    (.inl ⟨rfl,rfl⟩) (lin.added te mi md mu mw (pieces_split ci dd))

end
end IU11122
