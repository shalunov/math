import IU11121RowsDecompose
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


def Vanishes (V : ZFCModel.{0}) (L b f : V.obj) :=
  ∀ e, V.mem e b → (∀ x y, V.atPair L x y → ¬ V.mem y e) → qty V f e = 0

theorem charge_trace_le (al : FieldE V i b) (hf : ChargeE V b f)
    (zero : Vanishes V L b f) (ma : V.mem a b) (md : V.mem d b)
    (le : ∀ x y, V.atPair L x y → V.mem y a → V.mem y d) :
    qty V f a ≤ qty V f d := by
  rw [← charge_split al hf ma md,zero _ (inO al ma md) (by
    intro x y p h
    obtain ⟨l,r⟩ := (onO _ _ _ _).mp h
    exact r (le x y p l)),add_zero]
  exact charge_le al hf md (inM al ma md) fun z m => ((onM _ _ _ _).mp m).2

theorem shadow_piece (al : FieldE V i b) (sd : FieldE V S d) (hf : ChargeE V b f)
    (zero : Vanishes V L b f) (tr : ∀ a, V.mem a d → ∃ e, V.mem e b ∧ Shadow V L a e) :
    ∃ g, ChargeE V d g ∧ ∀ a e, V.mem a d → V.mem e b → Shadow V L a e → qty V g a = qty V f e := by
  obtain ⟨h,mh,sh⟩ := choose_shadows tr
  obtain ⟨r,hr⟩ := V.relate d (money V) (push h (V.env f))
    (fun s => ∃ e, V.atPair (s 2) (s 0) e ∧ V.atPair (s 3) e (s 1)) (by int16410)
  obtain ⟨g,mg,ev⟩ := select hr (by
    intro a ma
    exact ⟨_,(hf.1.2 _ (mh.2 _ ma).1).1,_,(mh.2 _ ma).2,(hf.1.2 _ (mh.2 _ ma).1).2⟩)
  have read (a e) (ma : V.mem a d) (me : V.mem e b) (z : Shadow V L a e) :
      qty V g a = qty V f e := by
    obtain ⟨j,hj,fj⟩ := ev a ma
    change V.atPair h a j at hj
    change V.atPair f j (V.app g a) at fj
    have je := map_at mh hj
    subst j
    have eq : qty V g a = qty V f (V.app h a) := amount_eq (by
      rw [qty_val mg ma,qty_val hf.1 (mh.2 _ ma).1,map_at hf.1 fj])
    rw [eq]
    have k (x y) (p : V.atPair L x y) := (sh a ma x y p).symm.trans (z _ _ p)
    exact le_antisymm (charge_trace_le al hf zero (mh.2 _ ma).1 me fun x y p => (k x y p).mp)
      (charge_trace_le al hf zero me (mh.2 _ ma).1 fun x y p => (k x y p).mpr)
  refine ⟨g,⟨mg,?_⟩,read⟩
  intro a u t ma mu dis un
  obtain ⟨A,mA,sa⟩ := tr _ ma
  obtain ⟨B,mB,sb⟩ := tr _ mu
  have sub : Shadow V L a (omitE V A B) := by
    intro x y p
    rw [onO,← sa _ _ p,← sb _ _ p]
    exact (and_iff_left_of_imp (dis x)).symm
  have sT : Shadow V L t (joinE V (omitE V A B) B) := by
    intro x y p
    rw [onJ,← sub _ _ p,← sb _ _ p,un]
  have m := inO al mA mB
  rw [read _ _ ma m sub,read _ _ mu mB sb,
    read _ _ (sd.2.2.2 _ _ _ ma mu un) (inJ al m mB) sT]
  exact hf.2 _ _ _ m mB (fun z p => ((onO _ _ _ _).mp p).2) (onJ _ _ _)

end
end IU11121.Spectra.FreshRows
