import LoomTest
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

def Wire (V : ZFCModel.{0}) (T i a n j : V.obj) :=
  ∃ x y, x = V.ordered i a ∧ y = V.ordered n j ∧ V.atPair T x y

def Values (V : ZFCModel.{0}) (o T i a F r : V.obj) :=
  V.sub r o ∧ ∀ n, V.mem n o → (V.mem n r ↔ ∃ j, V.mem j F ∧ Wire V T i a n j)

def Column (V : ZFCModel.{0}) (o π t a s : V.obj) :=
  V.sub s o ∧ ∀ n, V.mem n o → (V.mem n s ↔ Bit V π t a n)

def Success (V : ZFCModel.{0}) (o z u π T i a F t : V.obj) :=
  ∃ r s, Values V o T i a F r ∧ Column V o π t a s ∧ Execute V o z u π r s

def Computes (V : ZFCModel.{0}) (o z u π X Y T t F i : V.obj) :=
  V.mem i X ∧ ∀ a, V.mem a o → V.atPair Y i a → Success V o z u π T i a F t

def Narrow (V : ZFCModel.{0}) (X Y T L : V.obj) :=
  ∀ i a n j, V.mem i X → V.mem i V.omega → V.mem a V.omega → V.atPair Y i a →
    V.mem n V.omega → V.mem j V.omega → Wire V T i a n j → V.atPair L i j

def Ranked (V : ZFCModel.{0}) (L : V.obj) :=
  ∀ D, V.sub D V.omega → (∃ i, V.mem i D) →
    ∃ i, V.mem i D ∧ ∀ j, V.atPair L i j → ¬ V.mem j D

theorem success_def (V : ZFCModel.{0}) (o z u π T i a F t : Nat) :
    V.D (fun e => Success V (e o) (e z) (e u) (e π) (e T) (e i) (e a) (e F) (e t)) := by
  unfold Success Values Wire Column Bit Execute MarkedBit Position Address
  int16410

theorem computes_def (V : ZFCModel.{0}) (o z u π X Y T t F i : Nat) :
    V.D (fun e => Computes V (e o) (e z) (e u) (e π) (e X) (e Y) (e T) (e t) (e F) (e i)) := by
  unfold Computes
  repeat first | apply success_def | apply D.atPair | apply D.atom | apply D.every | apply D.both | apply D.imp

theorem causal (a : Narrow V X Y T L) (l : V.mem i V.omega) (h : V.sub F V.omega)
    (w : V.sub H V.omega) (p : ∀ j, V.atPair L i j → (V.mem j F ↔ V.mem j H)) :
    Computes V V.omega V.empty V.one π X Y T t F i ↔ Computes V V.omega V.empty V.one π X Y T t H i := by
  refine and_congr_right fun d => forall_congr' fun b => imp_congr_right fun c =>
    imp_congr_right fun e => exists_congr fun _ => exists_congr fun _ =>
      and_congr_left fun _ => and_congr_right fun _ => forall_congr' fun n =>
        imp_congr_right fun m => iff_congr Iff.rfl (exists_congr fun j => ?_)
  exact ⟨fun ⟨u,k⟩ => ⟨(p _ (a _ _ _ _ d l c e m (h _ u) k)).mp u,k⟩,
    fun ⟨u,k⟩ => ⟨(p _ (a _ _ _ _ d l c e m (w _ u) k)).mpr u,k⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
