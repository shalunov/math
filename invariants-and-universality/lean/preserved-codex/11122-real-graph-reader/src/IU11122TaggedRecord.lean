import IU11122Addresses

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

def RowBit (V : ZFCModel.{0}) (π ρ tag l t : V.obj) :=
  ∃ n q x, Address V π ρ tag n q t ∧ V.atPair l n x ∧ V.mem q x

def RawBit (V : ZFCModel.{0}) (π ρ nul one' r l t : V.obj) :=
  (∃ n a u, Slot V π n a u ∧ V.mem u r ∧ Slot V π nul u t) ∨ RowBit V π ρ one' l t

def PairBit (V : ZFCModel.{0}) (π ρ nul one' e l t : V.obj) :=
  (∃ n a, Address V π π nul n a t ∧ V.atPair e n a) ∨ RowBit V π ρ one' l t

def Paired (V : ZFCModel.{0}) (π ρ e l w : V.obj) :=
  ∀ t, V.mem t w ↔ PairBit V π ρ V.empty V.one e l t

theorem dRawBit (V : ZFCModel.{0}) (π ρ nul one' r l t : Nat) :
    V.D (fun s => RawBit V (s π) (s ρ) (s nul) (s one') (s r) (s l) (s t)) := by
  unfold RawBit RowBit Address Slot
  int16410

theorem dPairBit (V : ZFCModel.{0}) (π ρ nul one' e l t : Nat) :
    V.D (fun s => PairBit V (s π) (s ρ) (s nul) (s one') (s e) (s l) (s t)) := by
  unfold PairBit RowBit Address Slot
  int16410

theorem raw_to_pair (sl : Slots V J Q B π ρ) (rg : RealGraphs V X C J π R₀)
    (mi : V.mem i X) :
    RawBit V π ρ V.empty V.one (V.app R₀ i) l t ↔ PairBit V π ρ V.empty V.one (V.app C i) l t := by
  unfold RawBit PairBit
  apply or_congr _ Iff.rfl
  constructor
  · rintro ⟨n,a,u,h,m,k⟩
    have he : Address V π π V.empty n a t := ⟨_,h,k⟩
    obtain ⟨mn,ma⟩ := address_bound sl.1 rg.1 he
    obtain ⟨_,rfl,e⟩ := h
    exact ⟨_,_,he,(rg.2.2.2 i mi n a mn ma).mpr ((map_at rg.1 e).symm ▸ m)⟩
  rintro ⟨n,a,⟨u,h,k⟩,e⟩
  obtain ⟨mn,ma⟩ := address_bound sl.1 rg.1
    (show Address V π π V.empty n a t from ⟨_,h,k⟩)
  obtain ⟨_,rfl,p⟩ := h
  exact ⟨_,_,_,⟨_,rfl,p⟩,(map_at rg.1 p) ▸ (rg.2.2.2 i mi n a mn ma).mp e,k⟩

theorem pair_bit_nat (sl : Slots V J Q B π ρ) (h : PairBit V π ρ V.empty V.one e l t) :
    V.mem t V.omega := by
  rcases h with ⟨_,_,a,_⟩|⟨_,_,_,a,_⟩ <;> exact address_mem sl.2.2.2.1 a

theorem unpack_digit (sl : Slots V J Q B π ρ) (pa : Paired V π ρ e l w)
    (at' : Address V π π V.empty n a t) :
    V.mem t w ↔ V.atPair e n a := by
  rw [pa]
  constructor
  · rintro (⟨i,y,h,p⟩|⟨_,_,_,h,_⟩)
    · have m := sl.2.2.2.1
      have j := sl.2.2.2.2.1
      obtain ⟨rfl,rfl⟩ := address_inj m j m j at' h
      exact p
    exact (address_disjoint sl at' h).elim
  exact fun h => .inl ⟨_,_,at',h⟩

theorem unpack_symbol (sl : Slots V J Q B π ρ) (pa : Paired V π ρ e l w)
    (ml : V.Map l V.omega S) (at' : Address V π ρ V.one n q t) :
    V.mem t w ↔ V.mem q (V.app l n) := by
  rw [pa]
  constructor
  · rintro (⟨_,_,h,_⟩|⟨i,y,x,h,p,m⟩)
    · exact (address_disjoint sl h at').elim
    obtain ⟨rfl,rfl⟩ := address_inj sl.2.2.2.1 sl.2.2.2.2.1 sl.2.2.2.2.2.1 sl.2.2.2.2.2.2 at' h
    exact (map_at ml p).symm ▸ m
  have mn := (address_bound sl.2.2.1 sl.2.2.2.2.2.1 at').1
  exact fun h => .inr ⟨_,_,_,at',(ml.2 _ mn).2,h⟩

theorem collect_pair (sl : Slots V J Q B π ρ) (rg : RealGraphs V X C J π R₀)
    (ml : V.Map L X Y) :
    ∃ T, V.Map T X (V.power V.omega) ∧ ∀ i, V.mem i X →
      Paired V π ρ (V.app C i) (V.app L i) (V.app T i) := by
  obtain ⟨r,hr⟩ := V.relate X (V.power V.omega)
    (push R₀ (push L (push π (push ρ (push V.empty (V.env V.one)))))) (fun s =>
      ∃ u l, V.atPair (s 2) (s 0) u ∧ V.atPair (s 3) (s 0) l ∧
        ∀ t, V.mem t (s 1) ↔ RawBit V (s 4) (s 5) (s 6) (s 7) u l t)
    (by repeat' first | apply dRawBit | apply D.atPair | apply D.atom | apply D.both | apply D.iff | apply D.every | apply D.some)
  have mr := rg.2.2.1
  obtain ⟨T,mT,sel⟩ := select hr (by
    intro i mi
    obtain ⟨w,hw⟩ := V.cut V.omega
      (push π (push ρ (push V.empty (push V.one (push (V.app R₀ i) (V.env (V.app L i)))))))
      (fun t => RawBit V (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 0)) (dRawBit V 1 2 3 4 5 6 0)
    refine ⟨w,(V.laws.power_spec _ _).mpr (fun _ h => ((hw _).mp h).1),_,_,
      (mr.2 _ mi).2,(ml.2 _ mi).2,fun t => (hw t).trans (and_iff_right_of_imp ?_)⟩
    exact fun h => pair_bit_nat sl ((raw_to_pair sl rg mi).mp h))
  refine ⟨T,mT,?_⟩
  intro i mi t
  obtain ⟨u,l,eu,el,eq⟩ := sel _ mi
  change V.atPair R₀ i u at eu
  change V.atPair L i l at el
  rw [← map_at mr eu,← map_at ml el] at eq
  exact (eq t).trans (raw_to_pair sl rg mi)

end
end IU11122
