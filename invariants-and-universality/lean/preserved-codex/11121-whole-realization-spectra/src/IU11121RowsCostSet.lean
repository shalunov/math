import IU11121RowsPieces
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


theorem charge_zero (al : FieldE V i b) (hf : ChargeE V b f) :
    qty V f V.empty = 0 := by
  have h := hf.2 _ _ V.empty (inE al) (inE al)
    (fun z m => (V.laws.empty_spec z m).elim) (fun z => ⟨Or.inl,fun h => h.elim id id⟩)
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem charge_split (al : FieldE V i b) (hf : ChargeE V b f)
    (ma : V.mem a b) (md : V.mem d b) :
    qty V f (meetE V a d) + qty V f (omitE V a d) = qty V f a := by
  apply hf.2 _ _ _ (inM al ma md) (inO al ma md)
  · exact fun z p q => ((onO _ _ _ z).mp q).2 ((onM _ _ _ z).mp p).2
  intro z
  rw [onM,onO]
  tauto

theorem charge_part (al : FieldE V i b) (hf : ChargeE V b f)
    (ma : V.mem a b) (md : V.mem d b) (sub : V.sub d a) :
    qty V f d + qty V f (omitE V a d) = qty V f a := by
  have eq : meetE V a d = d := V.laws.ext _ _ fun z =>
    (onM _ _ _ z).trans (and_iff_right_of_imp (sub z))
  have k := charge_split al hf ma md
  rw [eq] at k
  exact k

theorem charge_le (al : FieldE V i b) (hf : ChargeE V b f)
    (ma : V.mem a b) (md : V.mem d b) (sub : V.sub d a) :
    qty V f d ≤ qty V f a :=
  (le_add_of_nonneg_right (amount_nonneg _)).trans_eq (charge_part al hf ma md sub)

def tariff (V : ZFCModel.{0}) (f g a u : V.obj) :=
  qty V f (meetE V a u) + qty V g (omitE V a u)

def Tariffs (V : ZFCModel.{0}) (b f g a : V.obj) (t : Amount V) :=
  ∃ u, V.mem u b ∧ tariff V f g a u = t

def Offers (V : ZFCModel.{0}) (b f g a t : V.obj) :=
  ∃ u y z l r, V.mem u b ∧ Intersection V.toSets a u y ∧ Diff V.toSets a u z ∧
    V.atPair f y l ∧ V.atPair g z r ∧ Add V.toSets l r t

theorem dOffers (V : ZFCModel.{0}) (b f g a t : Nat) :
    V.D (fun s => Offers V (s b) (s f) (s g) (s a) (s t)) := by
  unfold Offers Intersection Diff
  repeat' first | apply D.some | apply D.atom | apply D.iff | apply D.both | apply D.every |
    apply D.atPair | apply dAdd | apply D.neg

theorem tariff_read (al : FieldE V i b) (hf : ChargeE V b f) (hg : ChargeE V b g)
    (ma : V.mem a b) (t : Amount V) :
    Offers V b f g a t.val ↔ Tariffs V b f g a t := by
  constructor
  · rintro ⟨u,y,z,l,r,mu,my,mz,fl,gr,add⟩
    have ey : y = meetE V a u := V.laws.ext _ _ fun s => (my s).trans (onM _ _ _ s).symm
    have ez : z = omitE V a u := V.laws.ext _ _ fun s => (mz s).trans (onO _ _ _ s).symm
    subst y z
    refine ⟨u,mu,(amount_read _ _ _).mp ?_⟩
    rw [qty_val hf.1 (inM al ma mu),qty_val hg.1 (inO al ma mu),map_at hf.1 fl,map_at hg.1 gr]
    exact add
  rintro ⟨u,mu,rfl⟩
  exact ⟨u,_,_,_,_,mu,onM _ _ _,onO _ _ _,qty_at hf.1 (inM al ma mu),
    qty_at hg.1 (inO al ma mu),amount_sum _ _⟩

end
end IU11121.Spectra.FreshRows
