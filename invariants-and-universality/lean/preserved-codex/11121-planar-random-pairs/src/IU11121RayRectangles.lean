import IU11121AxisTest
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

variable {W : ZFCModel.{0}} (R : RandomOver V W k)

theorem lift_recurrent (hr : Recurrent V r) : Recurrent W (R.old r) := by
  refine ⟨lift_stream R hr.1,?_⟩
  intro a n ha hn
  rw [← lift_two R] at ha
  rw [← lift_omega R] at hn
  obtain ⟨v,hv,rfl⟩ := (R.membership _ _).mp ha
  obtain ⟨m,hm,rfl⟩ := (R.membership _ _).mp hn
  obtain ⟨t,ht,no,eq⟩ := hr.2 _ _ hv hm
  exact ⟨R.old t,by rw [← lift_omega R,lift_mem]; exact ht,
    by rwa [lift_mem],by rw [(lift_map R hr.1).2 _ ht,eq]⟩

theorem ray_at (V : ZFCModel.{0}) (i t : V.obj) : ∃ a, Ray V.toSets i t a := by
  obtain ⟨a,ha⟩ := V.cut i (V.env t) (fun s => V.sub (s 0) (s 1) ∧ s 0 ≠ s 1) (by sets16410)
  exact ⟨a,ha⟩

/-- The same two binary thresholds are interpreted by the rank maps of
the respective models. The sets tested in W are its actual product sets. -/
def RayBox {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (j x b z H i d u ρ l : V.obj) (I D X Y L : W.obj) :=
  ∀ r s, Recurrent V r → Recurrent V s →
    ∃ a v t e A B T, V.mem (V.app l r) i ∧ V.mem (V.app l s) i ∧
      Ray V.toSets i (V.app l r) a ∧ Ray V.toSets i (V.app l s) v ∧
      V.mem a d ∧ V.mem v d ∧ ProdSet V.toSets a v t ∧ V.mem t u ∧
      CutProduct V (V.app l r) (V.app l s) (V.app ρ t) ∧
      V.mem e b ∧ Pre V.toSets x z t e ∧
      W.mem (W.app L (R.old r)) I ∧ W.mem (W.app L (R.old s)) I ∧
      Ray W.toSets I (W.app L (R.old r)) A ∧ Ray W.toSets I (W.app L (R.old s)) B ∧
      W.mem A D ∧ W.mem B D ∧ ProdSet W.toSets A B T ∧
      ∀ α, V.mem α k → (ReadsEvent R j (V.app H α) e ↔
        W.mem (W.ordered (W.app X (R.old α)) (W.app Y (R.old α))) T)

variable {F' X I L Y B' C' F'' G' U D' ν : W.obj}
    {c' f' b₀ c₀ f₀ g₀ H l' μ ρ : V.obj}
variable (G : Data V R.bits R.space R.events c' f' R.ν)
variable (P : Data V j y b c f g) (Q : Data V V.omega x b₀ c₀ f₀ g₀)
variable (dw : Data W W.omega U B' C' F'' G')
include G P Q dw

theorem ray_boxes (arr : ArrayBit R F') (pt : PairTests R F' j y b g l' H)
    (rank : Ranks V x b₀ g₀ l) (unit : OpenUnit V (V.app g₀ x) i) (lb : Leb V.toSets i d μ)
    (plane : IndependentPlane V j y b g x l i d μ t u z ρ) (rect : RectangleLaw V d μ ρ)
    (rankW : Ranks W U B' G' L) (uw : OpenUnit W (W.app G' U) I) (lw : Leb W.toSets I D' ν)
    (ox : Outcome R F' l' V.empty I L X) (oy : Outcome R F' l' V.one I L Y) :
    RayBox R j y b z H i d u ρ l I D' X Y L := by
  obtain ⟨_,_,prod,dr,_,_,p,q,ax,ay,sq⟩ := plane
  intro r s hr hs
  have ri := (unit _).mpr (rank_inside Q rank hr)
  have si := (unit _).mpr (rank_inside Q rank hs)
  have rI := (uw _).mpr (rank_inside dw rankW (lift_recurrent R hr))
  have sI := (uw _).mpr (rank_inside dw rankW (lift_recurrent R hs))
  obtain ⟨a,ra⟩ := ray_at V i (V.app l r)
  obtain ⟨v,rv⟩ := ray_at V i (V.app l s)
  obtain ⟨A,rA⟩ := ray_at W I (W.app L (R.old r))
  obtain ⟨B,rB⟩ := ray_at W I (W.app L (R.old s))
  obtain ⟨t',pr⟩ := V.cartesian a v
  obtain ⟨T,pr'⟩ := W.cartesian A B
  have ha := lb.1.2.2.1 _ ⟨_,ri,ra⟩
  have hv := lb.1.2.2.1 _ ⟨_,si,rv⟩
  have ht := prod.2.2.1 _ ⟨_,_,ha,hv,pr⟩
  obtain ⟨e,he,pre,_⟩ := dr.2 _ ht
  refine ⟨a,v,t',e,A,B,T,ri,si,ra,rv,ha,hv,pr,ht,?_,he,pre,rI,sI,rA,rB,
    lw.1.2.2.1 _ ⟨_,rI,rA⟩,lw.1.2.2.1 _ ⟨_,sI,rB⟩,pr',?_⟩
  · have h := rect _ _ _ ha hv pr
    rwa [lb.2.2 _ _ ri ra,lb.2.2 _ _ si rv] at h
  intro α hα
  obtain ⟨_,_,_,_,_,_,wide,_⟩ := pt.2.2.1 _ hα
  obtain ⟨a',ha',ma,ea⟩ := axis_test R G P Q dw arr rank unit rankW wide (pt.2.1 _ hα)
    hα ax ox ((Q.alg.1 _).mpr hr.1) ri ra
  obtain ⟨v',hv',mv,ev⟩ := axis_test R G P Q dw arr rank unit rankW wide (pt.2.1 _ hα)
    hα ay oy ((Q.alg.1 _).mpr hs.1) si rv
  have cap : Intersection V.toSets a' v' e := by
    intro o
    rw [pre,ma,mv]
    by_cases h : V.mem o y
    · rw [sq.2 _ h,prod_mem pr]; tauto
    tauto
  have old := (lift_mem R _ _).mpr hα
  rw [read_meet R G P wide ha' hv' cap,ea,ev,prod_mem pr',rA,rB,
      and_iff_right (ox.1.2 _ old).1,and_iff_right (oy.1.2 _ old).1]

end
end IU11121.ProductSpace
