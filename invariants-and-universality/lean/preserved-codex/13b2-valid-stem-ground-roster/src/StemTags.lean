import StemMerge
/-! Count only bounded words and rounded cells. Neither the set of all
tags nor the raw family of finite subsets of the tags is used as a countable set. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.StemCode
variable {V : ZFCModel.{0}}

variable {B W T X Y : V.obj}

def Words (V : ZFCModel.{0}) (W : V.obj) :=
  ∀ u, V.mem u W ↔ ∃ k, V.mem k V.omega ∧ V.sub u k

theorem words (V : ZFCModel.{0}) : ∃ W, Words V W ∧ Count V W := by
  obtain ⟨W,h⟩ := V.cut (C V) (V.env V.omega)
    (fun s => ∃ k, V.mem k (s 1) ∧ V.sub (s 0) k) (by int16410)
  have w : Words V W := by
    intro u
    refine (h u).trans ⟨And.right,fun a => ⟨?_,a⟩⟩
    obtain ⟨k,hk,b⟩ := a
    exact bits_in ((V.laws.power_spec _ _).mpr b) hk
  obtain ⟨R,r⟩ := V.relate V.omega W (V.env W)
    (fun s => V.sub (s 1) (s 0)) (by int16410)
  change V.Rel V.omega W R (fun k u => V.sub u k) at r
  refine ⟨W,w,cover_bound (r := R) (omegaInf V) (V.refl_bound _) ?_ ?_⟩
  · intro u hu
    obtain ⟨k,hk,b⟩ := (w _).mp hu
    exact ⟨k,hk,(r.2 _ _ hk hu).mpr b⟩
  · intro k hk U hU
    refine trans (sub_bound ?_) (digits_count V k hk)
    intro u hu
    obtain ⟨a,b⟩ := (hU _).mp hu
    exact (V.laws.power_spec _ _).mpr ((r.2 _ _ hk a).mp b)

theorem count_product (h : V.Product X Y T) (a : Count V X) (b : Count V Y) :
    Count V T := by
  obtain ⟨O,o⟩ := V.cartesian V.omega V.omega
  exact trans (product_bound h o a b) (V.omega_square o)

def Rounded (V : ZFCModel.{0}) (o z : V.obj) :=
  ∃ i k u v, z = tag V i k u v ∧ V.mem i o ∧ V.mem k o ∧ V.sub u k ∧ V.sub v i

def Bank (V : ZFCModel.{0}) (B : V.obj) :=
  ∀ z, V.mem z B ↔ Rounded V V.omega z

theorem rounded_bank (A : Stock V) : ∃ B, Bank V B ∧ V.sub B A.tags ∧ Count V B := by
  obtain ⟨B,h⟩ := V.cut A.tags (V.env V.omega) (fun s => Rounded V (s 1) (s 0))
    (by unfold Rounded; repeat first | apply dTag | apply D.sub | apply D.atom | apply D.both | apply D.some)
  have b : Bank V B := by
    intro z
    refine (h z).trans ⟨And.right,fun a => ⟨?_,a⟩⟩
    obtain ⟨i,k,u,v,eq,hi,hk,hu,hv⟩ := a
    exact (A.table _).mpr ⟨_,_,_,_,hi,hk,bits_in ((V.laws.power_spec _ _).mpr hu) hk,
      bits_in ((V.laws.power_spec _ _).mpr hv) hi,eq⟩
  obtain ⟨W,w,c⟩ := words V
  obtain ⟨U,a⟩ := V.cartesian W W
  obtain ⟨L,l⟩ := V.cartesian V.omega U
  obtain ⟨T,t⟩ := V.cartesian V.omega L
  have o := V.refl_bound V.omega
  refine ⟨B,b,fun _ p => ((h _).mp p).1,trans (sub_bound ?_)
    (count_product t o (count_product l o (count_product a c c)))⟩
  intro z hz
  obtain ⟨i,k,u,v,rfl,hi,hk,hu,hv⟩ := (b _).mp hz
  exact (t _).mpr ⟨_,_,hi,(l _).mpr ⟨_,_,hk,(a _).mpr
    ⟨_,_,(w _).mpr ⟨_,hk,hu⟩,(w _).mpr ⟨_,hi,hv⟩,rfl⟩,rfl⟩,rfl⟩

theorem valid_sub {A : Stock V} (t : ValidStems A T) (b : Bank V B)
    {s : V.obj} (hs : V.mem s T) : V.sub s B ∧ FiniteSet V s := by
  obtain ⟨a,l,_,terms,bound⟩ := (t _).mp hs
  obtain ⟨h,f⟩ := (A.stemsets _).mp a
  refine ⟨?_,f⟩
  intro z hz
  obtain ⟨i,k,u,v,hi,hk,hu,hv,rfl⟩ := (A.table _).mp (h z hz)
  obtain ⟨j,_,m⟩ := terms _ (bound _ hi _ hk _ hu _ hv hz)
  obtain ⟨rfl,d,e⟩ := m.1 _ hk _ hu _ hv hz
  exact (b _).mpr ⟨_,_,_,_,rfl,hi,hk,d,e⟩

end IU13B2.Dyadic.StemCode
