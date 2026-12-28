import IU11121RowsPatternRead
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def Slot (V : ZFCModel.{0}) (A n i m Z H : V.obj) :=
  ∃ u v q, u = V.ordered i m ∧ v = V.ordered n u ∧ q = V.ordered Z H ∧ V.atPair A v q

theorem slot_iff :
    Slot V A n i m Z H ↔ V.atPair A (Triple V n i m) (V.ordered Z H) := by
  constructor
  · rintro ⟨u,v,q,rfl,rfl,rfl,hit⟩
    exact hit
  exact fun h => ⟨_,_,_,rfl,rfl,rfl,h⟩

def FormulaPass (V : ZFCModel.{0}) (L A n : V.obj) (bit : V.obj → Prop) :=
  ∀ i, V.mem i V.omega → ∃ m, V.mem m V.omega ∧ ∃ Z, V.mem Z L ∧ ∃ H, V.mem H L ∧
    Slot V A n i m Z H ∧ ∀ r, V.mem r V.omega → V.mem r Z → (V.mem r H ↔ bit r)

theorem assemble (tt : Tower V c t) (xt : Triples V X) (kl : V.Product L L K)
    (prod : V.Product X K B) (x s h : V.obj) :
    ∃ A, V.mem A (V.power B) ∧ ∀ n i m Z H, V.mem n V.omega → V.mem i V.omega →
      V.mem m V.omega → V.mem Z L → V.mem H L →
      (Slot V A n i m Z H ↔ Pattern V V.one V.omega x s h (V.app (V.app (V.app t n) i) m) Z H) := by
  obtain ⟨A,hA⟩ := V.cut B (push V.one (push V.omega (push x (push s (push h (V.env t))))))
    (fun a => ∃ n i m u v w Z H d z p, z = V.ordered i m ∧ d = V.ordered n z ∧
      p = V.ordered Z H ∧ a 0 = V.ordered d p ∧ V.atPair (a 6) n u ∧ V.atPair u i v ∧
      V.atPair v m w ∧ Pattern V (a 1) (a 2) (a 3) (a 4) (a 5) w Z H)
    (by unfold Pattern Controls; sets16410)
  refine ⟨A,(V.laws.power_spec _ _).mpr (fun _ m => ((hA _).mp m).1),?_⟩
  intro n i m Z H mn mi mm mZ mH
  obtain ⟨_,mt⟩ := tt.1
  obtain ⟨_,mv⟩ := (tt.2 _ mn).1
  have mw := (tt.2 _ mn).2 i mi
  rw [slot_iff]
  constructor
  · intro hit
    obtain ⟨_,n',i',m',u,v,w,Z',H',d,z,p,rfl,rfl,rfl,eq,en,ei,em,pat⟩ := (hA _).mp hit
    obtain ⟨eq1,eq2⟩ := ordered_inj (M := V) eq
    obtain ⟨rfl,rfl,rfl⟩ := triple_inj (V := V) eq1
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq2
    change V.atPair t n u at en
    rw [← map_at mt en] at ei
    rw [← map_at mv ei] at em
    rw [map_at mw em]
    exact pat
  intro pat
  exact (hA _).mpr ⟨(prod_mem (V := V) prod).mpr ⟨(xt _).mpr ⟨_,_,_,mn,mi,mm,rfl⟩,
    (prod_mem (V := V) kl).mpr ⟨mZ,mH⟩⟩,n,i,m,_,_,_,Z,H,_,_,_,rfl,rfl,rfl,rfl,
      (mt.2 n mn).2,(mv.2 i mi).2,(mw.2 m mm).2,pat⟩

theorem register_events (R : RandomOver V W k) (P : Data V R.bits R.space R.events c f R.ν)
    {U' : W.obj} (arr : ArrayBit R U') (li : Lists V L) (xt : Triples V X)
    (kl : V.Product L L K) (prod : V.Product X K B) (mg : V.Map g V.omega R.events) :
    ∃ s h A, V.sub s R.bits ∧ V.Map h s V.omega ∧ V.InjOn h s ∧ V.mem A (V.power B) ∧
      ∀ bit : V.obj → Prop, (∀ i, V.mem i s → (bit (V.app h i) ↔ W.app U' (R.old i) = R.old V.one)) →
        ∀ n, V.mem n V.omega → (W.mem (R.old (V.app g n)) R.G ↔ FormulaPass V L A n bit) := by
  obtain ⟨t,tt,ev⟩ := named_events R P mg
  obtain ⟨s,ss,⟨h,mh,ih⟩,ctl⟩ := tower_controls P tt
  obtain ⟨A,mA,slot⟩ := assemble tt xt kl prod R.space s h
  refine ⟨s,h,A,ss,mh,ih,mA,?_⟩
  intro bit read n mn
  rw [ev _ mn]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro mi
  apply exists_congr
  intro m
  apply and_congr_right
  intro mm
  obtain ⟨u,fu,ctr⟩ := ctl n i m mn mi mm
  obtain ⟨D,_,tab⟩ := pattern_table kl R.space s h (V.app (V.app (V.app t n) i) m)
  rw [read_patterns R P arr li ss mh ih (P.field (((tt.2 _ mn).2 _ mi).2 _ mm).1)
    fu ctr tab bit read]
  exact exists_congr fun Z => and_congr_right fun mZ => exists_congr fun H =>
    and_congr_right fun mH => and_congr
      ((tab _ _ mZ mH).trans (slot _ _ _ _ _ mn mi mm mZ mH).symm) Iff.rfl

end
end IU11121.Spectra.FreshRows
