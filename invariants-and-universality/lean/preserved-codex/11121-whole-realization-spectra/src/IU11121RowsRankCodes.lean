import IU11121RowsOrdinalCode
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


def OrderCodes (V : ZFCModel.{0}) (S c z F J : V.obj) :=
  Listings V F J ∧ V.Map z V.omegaOne S ∧ ∀ m n, V.mem m V.omega → V.mem n V.omega →
    ∃ t, V.mem t c ∧ ∀ a, V.mem a V.omegaOne → (V.mem (V.app z a) t ↔
      V.mem (V.app (V.app F a) m) (V.app (V.app F a) n))

theorem first_ranks (ls : Listings V F J) (ma : V.mem a V.omegaOne)
    (mn : V.mem n V.omega) : V.mem (V.app (V.app F a) n) V.omegaOne :=
  (one_ord V).1 _ (next_countable ma) _ (((ls.2 _ ma).1.2 _ mn).1)

theorem rank_bits (ls : Listings V F J) (P : V.Product V.omega V.omega K)
    (mh : V.Map h K V.omega) (ih : V.InjOn h K) :
    ∃ B, V.Map B V.omegaOne (V.power V.omega) ∧
      ∀ a m n, V.mem a V.omegaOne → V.mem m V.omega → V.mem n V.omega →
      (V.mem (V.app h (V.ordered m n)) (V.app B a) ↔
        V.mem (V.app (V.app F a) m) (V.app (V.app F a) n)) := by
  obtain ⟨T,hT⟩ := V.relate V.omegaOne (V.power V.omega) (push h (push F (V.env V.omega)))
    (fun s => ∀ i, V.mem i (s 1) ↔ V.mem i (s 4) ∧
      ∃ m n f x y w, w = V.ordered m n ∧ V.atPair (s 2) w i ∧ V.atPair (s 3) (s 0) f ∧
        V.atPair f m x ∧ V.atPair f n y ∧ V.mem x y)
    (by int16410)
  obtain ⟨B,mB,read⟩ := select hT (by
    intro a _
    obtain ⟨u,hu⟩ := V.cut V.omega (push h (push F (V.env a)))
      (fun s => ∃ m n f x y w, w = V.ordered m n ∧ V.atPair (s 1) w (s 0) ∧ V.atPair (s 2) (s 3) f ∧
        V.atPair f m x ∧ V.atPair f n y ∧ V.mem x y)
      (by int16410)
    exact ⟨u,(V.laws.power_spec _ _).mpr fun _ m => ((hu _).mp m).1,hu⟩)
  refine ⟨_,mB,?_⟩
  intro a m n ma mm mn
  have pair := (P _).mpr ⟨m,n,mm,mn,rfl⟩
  have mf := (ls.2 _ ma).1
  constructor
  · intro hit
    obtain ⟨_,i,j,f,x,y,_,rfl,p,q,r,t,lt⟩ := (read _ ma _).mp hit
    change V.atPair h (V.ordered i j) (V.app h (V.ordered m n)) at p
    change V.atPair F a f at q
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V)
      (ih _ _ (pair_domain mh p).1 pair (map_at mh p))
    rw [← map_at ls.1 q] at r t
    rw [map_at mf r,map_at mf t]
    exact lt
  intro lt
  exact (read _ ma _).mpr ⟨(mh.2 _ pair).1,_,_,_,_,_,_,rfl,(mh.2 _ pair).2,(ls.1.2 _ ma).2,
    (mf.2 _ mm).2,(mf.2 _ mn).2,lt⟩

theorem rank_codes (V : ZFCModel.{0}) :
    ∃ S c z F J, (∀ y, V.mem y S ↔ IU11122.SignedCut V y) ∧ IU11122.Rays V S c ∧
      OrderCodes V S c z F J := by
  obtain ⟨F,J,ls⟩ := choose_listings V
  obtain ⟨K,P⟩ := V.cartesian V.omega V.omega
  obtain ⟨h,mh,ih⟩ := square (M := V) ⟨V.omega_card,.inl rfl⟩ P
  obtain ⟨B,mB,bits⟩ := rank_bits ls P mh ih
  obtain ⟨_,_,int,_,_⟩ := IU11122.make_interval V
  obtain ⟨S,hs⟩ := IU11122.signed_space int
  obtain ⟨_,dy⟩ := IU11122.make_dyadic V
  obtain ⟨b,c,E,H,ch⟩ := IU11122.real_chart dy hs
  obtain ⟨T,hT⟩ := V.relate V.omegaOne S (push B (V.env E))
    (fun s => ∃ u, V.atPair (s 2) (s 0) u ∧ V.atPair (s 3) u (s 1)) (by int16410)
  obtain ⟨z,mz,ev⟩ := select hT (by
    intro a ma
    have me := ch.1.1.2 _ (mB.2 _ ma).1
    exact ⟨_,me.1,_,(mB.2 _ ma).2,me.2⟩)
  refine ⟨S,c,z,F,J,hs,ch.2.2.2.1,ls,mz,?_⟩
  intro m n mm mn
  obtain ⟨u,mu,hu⟩ := IU11122.obs_ray ch.2.2.1 (V.app h (V.ordered m n))
  obtain ⟨t,mt,ht⟩ := ch.2.2.2.2.2.2 _ mu
  refine ⟨t,mt,?_⟩
  intro a ma
  obtain ⟨v,bv,ve⟩ := ev a ma
  change V.atPair B a v at bv
  change V.atPair E v (V.app z a) at ve
  rw [← map_at mB bv] at ve
  have eq : V.app H (V.app z a) = V.app B a := by
    rw [← map_at ch.1.1 ve]
    exact ch.2.1.2.1 _ ((V.laws.power_spec _ _).mp (mB.2 _ ma).1)
  rw [ht,and_iff_right (mz.2 _ ma).1,eq,hu _ (mB.2 _ ma).1]
  exact bits a m n ma mm mn

end
end IU11121.Spectra.FreshRows
