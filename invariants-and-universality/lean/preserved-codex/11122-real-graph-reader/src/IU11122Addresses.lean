import IU11122CheckedChart

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

def Slots (V : ZFCModel.{0}) (J Q B π ρ : V.obj) :=
  V.Product V.omega V.omega J ∧ (∀ q, V.mem q Q ↔ SignedQ V q) ∧
  V.Product V.omega Q B ∧ V.Map π J V.omega ∧ V.InjOn π J ∧
  V.Map ρ B V.omega ∧ V.InjOn ρ B

theorem signed_count (jp : V.Product V.omega V.omega J) (sq : ∀ q, V.mem q Q ↔ SignedQ V q) :
    V.AtMost Q V.omega := by
  obtain ⟨T,ht⟩ := V.cartesian V.two J
  have ct : V.AtMost V.two V.omega :=
    sub_bound (M := V) (V.omega_ord.1 _ (V.laws.infinity.1.2 _ (1 : N V).num))
  have sub : V.sub Q T := by
    intro q m
    obtain ⟨a,b,_,rfl|⟨_,rfl⟩⟩ := (sq _).mp m
    · exact (ht _).mpr ⟨_,_,(two_iff V.laws _).mpr (.inl rfl),(jp _).mpr ⟨_,_,a.num,b.num,rfl⟩,rfl⟩
    exact (ht _).mpr ⟨_,_,(two_iff V.laws _).mpr (.inr rfl),(jp _).mpr ⟨_,_,a.num,b.num,rfl⟩,rfl⟩
  exact ZFCModel.trans (sub_bound sub) (pair_count ht ct (V.omega_square jp))

theorem make_slots (jp : V.Product V.omega V.omega J) (rg : RealGraphs V X C J π R₀) :
    ∃ Q B ρ, Slots V J Q B π ρ := by
  obtain ⟨Q,hq⟩ := signed_pool V
  obtain ⟨B,hb⟩ := V.cartesian V.omega Q
  obtain ⟨ρ,mr,ir⟩ := pair_count hb (V.refl_bound _) (signed_count jp hq)
  exact ⟨Q,B,ρ,jp,hq,hb,rg.1,rg.2.1,mr,ir⟩

def Slot (V : ZFCModel.{0}) (π n a u : V.obj) :=
  ∃ v, v = V.ordered n a ∧ V.atPair π v u

def Address (V : ZFCModel.{0}) (π ρ tag n a t : V.obj) :=
  ∃ u, Slot V ρ n a u ∧ Slot V π tag u t

def addr (V : ZFCModel.{0}) (π ρ tag n a : V.obj) :=
  V.app π (V.ordered tag (V.app ρ (V.ordered n a)))

theorem slot_inj (mp : V.Map π J V.omega) (ip : V.InjOn π J)
    (s : Slot V π n a t) (e : Slot V π i b t) : n = i ∧ a = b := by
  obtain ⟨_,rfl,h⟩ := s
  obtain ⟨_,rfl,k⟩ := e
  exact ordered_inj (M := V) (ip _ _ (pair_domain mp h).1 (pair_domain mp k).1
    ((map_at mp h).trans (map_at mp k).symm))

theorem address_inj (mp : V.Map π J V.omega) (ip : V.InjOn π J)
    (mr : V.Map ρ B V.omega) (ir : V.InjOn ρ B)
    (s : Address V π ρ u n a t) (e : Address V π ρ u i b t) : n = i ∧ a = b := by
  obtain ⟨k,h,l⟩ := s
  obtain ⟨w,h',l'⟩ := e
  obtain ⟨_,rfl⟩ := slot_inj mp ip l l'
  exact slot_inj mr ir h h'

theorem address_disjoint (sl : Slots V J Q B π ρ)
    (s : Address V π π V.empty n a t) (e : Address V π ρ V.one i b t) : False := by
  obtain ⟨_,_,l⟩ := s
  obtain ⟨_,_,l'⟩ := e
  exact tag_neq V (slot_inj sl.2.2.2.1 sl.2.2.2.2.1 l l').1

theorem address_spec (jp : V.Product V.omega V.omega J) (mp : V.Map π J V.omega)
    (pr : V.Product V.omega Y B) (mr : V.Map ρ B V.omega)
    (mu : V.mem u V.omega) (mn : V.mem n V.omega) (ma : V.mem a Y) :
    Address V π ρ u n a (addr V π ρ u n a) := by
  have e := mr.2 _ ((pr _).mpr ⟨n,a,mn,ma,rfl⟩)
  exact ⟨_,⟨_,rfl,e.2⟩,_,rfl,(mp.2 _ ((jp _).mpr ⟨_,_,mu,e.1,rfl⟩)).2⟩

theorem address_bound (pr : V.Product V.omega Y B) (mr : V.Map ρ B V.omega)
    (e : Address V π ρ u n a t) : V.mem n V.omega ∧ V.mem a Y := by
  obtain ⟨_,⟨_,rfl,k⟩,_⟩ := e
  obtain ⟨_,_,mn,ma,eq⟩ := (pr _).mp (pair_domain mr k).1
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  exact ⟨mn,ma⟩

theorem address_mem (mp : V.Map π J V.omega) (e : Address V π ρ u n a t) : V.mem t V.omega := by
  obtain ⟨_,_,_,_,k⟩ := e
  exact (pair_domain mp k).2

theorem digit_addr (sl : Slots V J Q B π ρ) (mn : V.mem n V.omega) (ma : V.mem a V.omega) :
    Address V π π V.empty n a (addr V π π V.empty n a) :=
  address_spec sl.1 sl.2.2.2.1 sl.1 sl.2.2.2.1 V.laws.infinity.1.1 mn ma

theorem letter_addr (sl : Slots V J Q B π ρ) (mn : V.mem n V.omega) (mq : SignedQ V q) :
    Address V π ρ V.one n q (addr V π ρ V.one n q) :=
  address_spec sl.1 sl.2.2.2.1 sl.2.2.1 sl.2.2.2.2.2.1 (1 : N V).num mn ((sl.2.1 _).mpr mq)

end
end IU11122
