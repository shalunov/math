import IU11121RowsCostSet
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


def LowerOffer (V : ZFCModel.{0}) (C b f g a r : V.obj) :=
  ∀ t, V.mem t C → Offers V b f g a t → V.sub r t

theorem dLowerOffer (V : ZFCModel.{0}) (C b f g a r : Nat) :
    V.D (fun s => LowerOffer V (s C) (s b) (s f) (s g) (s a) (s r)) := by
  unfold LowerOffer
  apply D.every
  apply D.imp
  apply D.atom
  apply D.imp
  · exact dOffers V (b+1) (f+1) (g+1) (a+1) 0
  exact D.sub V (r+1) 0

theorem lower_read (al : FieldE V i b) (hf : ChargeE V b f) (hg : ChargeE V b g)
    (ma : V.mem a b) (z : Amount V) :
    LowerOffer V (money V) b f g a z.val ↔ ∀ y, Tariffs V b f g a y → z ≤ y := by
  refine ⟨fun h y t => h _ ((bank _ _).mpr y.cut) ((tariff_read al hf hg ma y).mpr t),?_⟩
  intro h r m o
  let t : Amount V := ⟨_,(bank _ _).mp m⟩
  exact h t ((tariff_read al hf hg ma t).mp o)

def BestOffer (V : ZFCModel.{0}) (C b f g a r : V.obj) :=
  LowerOffer V C b f g a r ∧
    ∀ t, V.mem t C → LowerOffer V C b f g a t → V.sub t r

def MinorE (V : ZFCModel.{0}) (b f g h : V.obj) :=
  V.Map h b (money V) ∧ ∀ a, V.mem a b →
    (∀ u, V.mem u b → qty V h a ≤ tariff V f g a u) ∧
    ∀ z, (∀ y, Tariffs V b f g a y → z ≤ y) → z ≤ qty V h a

theorem minor_map (al : FieldE V i b) (hf : ChargeE V b f) (hg : ChargeE V b g) :
    ∃ h, MinorE V b f g h := by
  obtain ⟨r,hr⟩ := V.relate b (money V) (push (money V) (push b (push f (V.env g))))
    (fun s => BestOffer V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1)) (by
      unfold BestOffer
      apply D.both (dLowerOffer V 5 6 7 8 0 1)
      apply D.every
      apply D.imp
      apply D.atom
      apply D.imp (dLowerOffer V 6 7 8 9 1 0)
      exact D.sub V 0 2)
  obtain ⟨h,mh,ev⟩ := select hr (by
    intro a ma
    obtain ⟨S,cs⟩ := V.cut (money V) (push b (push f (push g (V.env a))))
      (fun s => Offers V (s 1) (s 2) (s 3) (s 4) (s 0)) (dOffers V 1 2 3 4 0)
    have codes : Codes V S (Tariffs V b f g a) := by
      intro z
      rw [cs]
      constructor
      · rintro ⟨m,o⟩
        let t : Amount V := ⟨z,(bank _ _).mp m⟩
        exact ⟨t,rfl,(tariff_read al hf hg ma t).mp o⟩
      rintro ⟨t,rfl,p⟩
      exact ⟨(bank _ _).mpr t.cut,(tariff_read al hf hg ma t).mpr p⟩
    obtain ⟨t,lo,up⟩ := amount_inf codes ⟨_,_,al.2.1,rfl⟩
    refine ⟨_,(bank _ _).mpr t.cut,(lower_read al hf hg ma t).mpr lo,fun z m l => ?_⟩
    let d : Amount V := ⟨z,(bank _ _).mp m⟩
    exact up d ((lower_read al hf hg ma d).mp l))
  refine ⟨h,mh,fun a ma => ?_⟩
  have best : BestOffer V (money V) b f g a (qty V h a).val := by
    rw [qty_val mh ma]
    exact ev a ma
  exact ⟨fun u mu => (lower_read al hf hg ma _).mp best.1 _ ⟨u,mu,rfl⟩,
    fun t l => best.2 _ ((bank _ _).mpr t.cut) ((lower_read al hf hg ma t).mpr l)⟩

end
end IU11121.Spectra.FreshRows
