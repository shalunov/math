import IU11121RowsFreshHits
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def ThinImage (V : ZFCModel.{0}) (S c ν h a w G : V.obj) :=
  (∀ y, V.mem y G → ∃ z, V.mem z S ∧ ¬ V.mem z a ∧ V.atPair h z y) ∧
    ∃ e t, V.mem e c ∧ V.atPair ν e t ∧ ¬ V.mem (V.ordered V.one (V.succ (V.succ w))) t ∧
      ∀ z y, V.mem z S → ¬ V.mem z e → V.atPair h z y → V.mem y G

theorem thin_image (pr : Probability V.toSets S c ν)
    (meas : Meas V.toSets S c p d h) (sq : ProdSet V.toSets V.omega V.omega Q)
    (cube : ProdSet V.toSets V.omega Q U) (mf : V.Map f V.omega Q)
    (onto : V.Onto f V.omega Q) (ev : Evaluation V i b μ p d ρ A B C r)
    (pg : Program V i Q U A B C) (ma : V.mem a c) (zero : V.app ν a = V.empty)
    (mw : V.mem w V.omega) :
    ∃ G, V.sub G p ∧ Bounded V G f A B C ∧ ThinImage V S c ν h a w G := by
  let q : N V := ⟨w,mw⟩
  have pos := N.one_pos.trans (gap_next q)
  obtain ⟨v,dif⟩ := difference V.laws S a
  obtain ⟨e,G,me,sm,sub,bd,read⟩ :=
    bounded_image pr meas sq cube mf onto ev pg (IU11122.double_pos pos) v
  obtain ⟨u,mu,un⟩ := IU11122.prefix_event_pair pr.1 ma me
  have small : IU11122.Small V ν u (q+1+1).val := IU11122.small_cup pr ma me un pos
    (by unfold IU11122.Small;rw [zero];exact V.laws.empty_spec _) sm
  obtain ⟨_,mν⟩ := pr.2.1
  unfold IU11122.Small at small
  rw [next_val,next_val] at small
  refine ⟨G,sub,bd,?_,u,_,mu,(mν.2 _ mu).2,small,?_⟩
  · intro y my
    obtain ⟨z,mz,_,mv,rfl⟩ := (read _).mp my
    exact ⟨z,mz,((dif _).mp mv).2,(meas.1.2 _ mz).2⟩
  intro z y mz no edge
  exact (read _).mpr ⟨z,mz,fun m => no ((un _).mpr (.inr m)),
    (dif _).mpr ⟨mz,fun m => no ((un _).mpr (.inl m))⟩,map_at meas.1 edge⟩

theorem dImage (V : ZFCModel.{0}) (S c ν h a w G : Nat) :
    V.D (fun z => ThinImage V (z S) (z c) (z ν) (z h) (z a) (z w) (z G)) := by
  unfold ThinImage
  repeat' first | apply D.some | apply D.both | apply D.every | apply D.neg | apply D.imp |
    apply D.atom | apply D.atPair | apply liftatom | apply tOrdered | apply tOne | apply tSucc | apply tIndex

theorem dUniformBound (V : ZFCModel.{0}) (G f A B C : Nat) :
    V.D (fun z => Bounded V (z G) (z f) (z A) (z B) (z C)) := by
  unfold Bounded Truth Below Recursive.Seen Witness Sets.sub
  repeat' first | apply D.every | apply D.neg | apply D.imp | apply D.some | apply D.both | apply D.either |
    apply D.iff | apply D.atom | apply D.atPair | apply liftatom | apply tOmega | apply tIndex

end
end IU11121.Spectra.FreshRows
