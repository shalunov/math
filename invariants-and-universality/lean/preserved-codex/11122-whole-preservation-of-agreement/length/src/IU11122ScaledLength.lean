import IU11122CellSpan

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

/-- A rational length dominated by a fixed positive multiple of a charge. -/
def ScaledLength (K : N V) (x y : V.obj) :=
  ∃ a b : N V, 0 < b ∧ Weight a b x ∧ ∃ l, Weight a (b*K) l ∧ V.sub l y

theorem dScaledLength (V : ZFCModel.{0}) (k x y : Nat) :
    V.D (fun z => ∃ a b t l, V.mem a V.omega ∧ V.mem b V.omega ∧ b ≠ V.empty ∧
      NatMul V.toSets b (z k) t ∧ (∀ q, V.mem q (z x) ↔ Low V a b q) ∧
      (∀ q, V.mem q l ↔ Low V a t q) ∧ V.sub l (z y)) := by
  repeat' first | apply codeNatMul | apply dLow | apply D.some | apply D.both | apply D.iff | apply D.atom | apply D.every | apply D.neg | apply D.imp | apply liftatom | apply lifteq | apply tIndex | apply tOmega | apply tEmpty

theorem scaled_iff : ScaledLength K x y ↔
    ∃ a b t l, V.mem a V.omega ∧ V.mem b V.omega ∧ b ≠ V.empty ∧
      NatMul V.toSets b K.val t ∧ (∀ q, V.mem q x ↔ Low V a b q) ∧
      (∀ q, V.mem q l ↔ Low V a t q) ∧ V.sub l y := by
  constructor
  · rintro ⟨a,b,hb,w,l,wl,sub⟩
    exact ⟨_,_,_,l,a.num,b.num,N.pos.mp hb,(mul_iff (A:=b) (B:=K)).mpr rfl,w,wl,sub⟩
  rintro ⟨a,b,t,l,ma,mb,hb,mul,w,wl,sub⟩
  let d : N V := ⟨b,mb⟩
  obtain rfl := (mul_iff (A:=d) (B:=K)).mp mul
  exact ⟨⟨a,ma⟩,d,N.pos.mpr hb,w,l,wl,sub⟩

theorem zero_length (hd : 0 < D) : Weight 0 D V.empty := by
  obtain ⟨v,h⟩ := low_set 0 D
  rwa [weight_zero hd h] at h

theorem scaled_empty (hk : 0 < K) (y : V.obj) : ScaledLength K V.empty y :=
  ⟨0,1,N.one_pos,zero_length N.one_pos,V.empty,zero_length (times_pos N.one_pos hk),
    fun _ h => (V.laws.empty_spec _ h).elim⟩

theorem scaled_merge (hk : 0 < K) (hx : ScaledLength K x u) (hy : ScaledLength K y v)
    (cz : Cut V.toSets z) (cu : Cut V.toSets u) (cv : Cut V.toSets v) (cw : Cut V.toSets w)
    (ad : Add V.toSets x y z) (ad' : Add V.toSets u v w) : ScaledLength K z w := by
  obtain ⟨a,b,hb,wx,l,wl,sl⟩ := hx
  obtain ⟨c,d,hd,wy,r,wr,sr⟩ := hy
  have bd := times_pos hb hd
  have bk := times_pos hb hk
  have dk := times_pos hd hk
  have pk := times_pos bd hk
  have u₁ := (weight_scale hb hd).mpr wx
  have v₁ := (weight_scale hd hb).mpr wy
  have l₁ := (weight_scale bk hd).mpr wl
  have r₁ := (weight_scale dk hb).mpr wr
  rw [mul_comm d b] at v₁
  rw [mul_right_comm b K d] at l₁
  rw [mul_right_comm d K b,mul_comm d b] at r₁
  obtain ⟨t,wt⟩ := low_set (a*d+c*b) (b*d)
  obtain ⟨o,wo⟩ := low_set (a*d+c*b) (b*d*K)
  have eq := charge_add_unique (weight_cut hb wx) (weight_cut hd wy) cz (weight_cut bd wt)
    ad (weight_add bd u₁ v₁ wt)
  subst z
  exact ⟨_,_,bd,wt,o,wo,add_mono (weight_cut bk wl) (weight_cut dk wr) (weight_cut pk wo)
    cu cv cw (weight_add pk l₁ r₁ wo) ad' sl sr⟩

theorem scaled_ceiling (hk : 0 < K) (hm : 0 < M) (h : ScaledLength K x y)
    (small : ¬V.mem (frac 1 (M*K)) y) : ¬V.mem (frac 1 M) x := by
  obtain ⟨a,b,hb,wx,l,wl,le⟩ := h
  intro m
  have lt := (frac_lt (A:=1) (C:=a) hm hb).mp ((wx _).mp m).2
  refine small (le _ ((wl _).mpr ⟨positive N.one_pos (times_pos hm hk),
    (frac_lt (A:=1) (C:=a) (times_pos hm hk) (times_pos hb hk)).mpr ?_⟩))
  rw [← mul_assoc,← mul_assoc]
  exact times_lt lt hk

end
end IU11122
