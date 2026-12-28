import IU11121RowsMinus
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


def meetE (V : ZFCModel.{0}) (a b : V.obj) : V.obj := (intersection V.laws a b).choose
def omitE (V : ZFCModel.{0}) (a b : V.obj) : V.obj := (difference V.laws a b).choose
def joinE (V : ZFCModel.{0}) (a b : V.obj) : V.obj := (union_set V a b).choose

theorem onM (V : ZFCModel.{0}) (a b x : V.obj) :
    V.mem x (meetE V a b) ↔ V.mem x a ∧ V.mem x b := (intersection V.laws a b).choose_spec x
theorem onO (V : ZFCModel.{0}) (a b x : V.obj) :
    V.mem x (omitE V a b) ↔ V.mem x a ∧ ¬ V.mem x b := (difference V.laws a b).choose_spec x
theorem onJ (V : ZFCModel.{0}) (a b x : V.obj) :
    V.mem x (joinE V a b) ↔ V.mem x a ∨ V.mem x b := (union_set V a b).choose_spec x

def FieldE (V : ZFCModel.{0}) (i b : V.obj) :=
  V.sub b (V.power i) ∧ V.mem i b ∧
  (∀ a d t, V.mem a b → V.mem d b → Diff V.toSets a d t → V.mem t b) ∧
  ∀ a d t, V.mem a b → V.mem d b → UnionOf V.toSets a d t → V.mem t b

theorem sigma_field (sig : Sigma V.toSets i b) : FieldE V i b :=
  ⟨sig.1,sig.2.1,sig.2.2.1,fun _ _ _ ma md => sigma_cup sig ma md⟩

theorem field_sub (al : FieldE V i b) (ma : V.mem a b) : V.sub a i :=
  (V.laws.power_spec _ _).mp (al.1 a ma)

theorem inO (al : FieldE V i b) (ma : V.mem a b) (md : V.mem d b) :
    V.mem (omitE V a d) b := al.2.2.1 _ _ _ ma md (onO _ _ _)

theorem inJ (al : FieldE V i b) (ma : V.mem a b) (md : V.mem d b) :
    V.mem (joinE V a d) b := al.2.2.2 _ _ _ ma md (onJ _ _ _)

theorem inM (al : FieldE V i b) (ma : V.mem a b) (md : V.mem d b) :
    V.mem (meetE V a d) b := by
  apply al.2.2.1 _ _ _ ma (inO al ma md)
  intro z
  rw [onO,onM]
  tauto

theorem inE (al : FieldE V i b) : V.mem V.empty b :=
  al.2.2.1 _ _ _ al.2.1 al.2.1 fun _ => iff_of_false (V.laws.empty_spec _) fun h => h.2 h.1

def money (V : ZFCModel.{0}) := (all_cuts V).choose
theorem bank (V : ZFCModel.{0}) (x : V.obj) : V.mem x (money V) ↔ Cut V.toSets x :=
  (all_cuts V).choose_spec x

def qty (V : ZFCModel.{0}) (f a : V.obj) : Amount V := by
  classical
  exact if h : Cut V.toSets (V.app f a) then ⟨_,h⟩ else 0

theorem qty_val (m : V.Map f b (money V)) (ma : V.mem a b) :
    (qty V f a).val = V.app f a := by
  unfold qty
  rw [dite_eq_left ((bank _ _).mp (m.2 a ma).1)]

theorem qty_at (m : V.Map f b (money V)) (ma : V.mem a b) :
    V.atPair f a (qty V f a).val := (qty_val m ma).symm ▸ (m.2 a ma).2

def ChargeE (V : ZFCModel.{0}) (b f : V.obj) :=
  V.Map f b (money V) ∧ ∀ a d t, V.mem a b → V.mem d b → Disjoint V.toSets a d →
    UnionOf V.toSets a d t → qty V f a + qty V f d = qty V f t

theorem probability_charge (pr : Probability V.toSets i b μ) : ChargeE V b μ := by
  obtain ⟨R,m⟩ := pr.2.1
  have mp : V.Map μ b (money V) := ⟨m.1,fun a ma =>
    ⟨(bank _ _).mpr (pr.2.2.1 _ ma),(m.2 _ ma).2⟩⟩
  refine ⟨mp,fun a d t ma md dis un => (amount_read _ _ _).mp ?_⟩
  rw [qty_val mp ma,qty_val mp md,qty_val mp (sigma_cup pr.1 ma md un)]
  exact pr.2.2.2.2.2.1 a d t ma md dis un

end
end IU11121.Spectra.FreshRows
