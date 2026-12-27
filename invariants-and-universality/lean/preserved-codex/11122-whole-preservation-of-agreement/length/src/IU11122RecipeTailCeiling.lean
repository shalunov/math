import IU11122RecipeTailStep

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

variable {π : V.obj}

def TailOverflow (V : ZFCModel.{0}) (P R d h m k n : V.obj) :=
  ∃ p s v w t, V.mem p R ∧ TailRecipe V P n p ∧ RawCharges V h p s ∧ V.atPair s k v ∧
    V.atPair d n w ∧ NatMul V.toSets m w t ∧ V.mem (V.ordered V.one t) v

theorem dTailOverflow (V : ZFCModel.{0}) (P R d h m k n : Nat) :
    V.D (fun z => TailOverflow V (z P) (z R) (z d) (z h) (z m) (z k) (z n)) := by
  unfold TailOverflow
  repeat' first | apply dTailRecipe | apply dRawCharges | apply codeNatMul | apply D.atPair |
    apply D.both | apply D.some | apply D.atom | apply liftatom | apply tIndex |
    apply tOrdered | apply tOne

variable (fam : BoxFamily V Z J R W π d M.val h P)
include fam

theorem BoxFamily.over_iff (n : N V) (mk : V.mem k V.omega) :
    TailOverflow V P R d h M.val k n.val ↔
    ∃ p s, V.Map p V.omega J ∧ TailRecipe V P n.val p ∧ Totals V h p s ∧
      V.mem (frac 1 (M*fam.dy.width n)) (V.app s k) := by
  constructor
  · rintro ⟨p,s,v,w,t,m,tail,cs,e,edge,mul,hit⟩
    have mp := (fam.space p).mp m
    have tot := (raw_length_totals fam.lengths mp).mp cs
    obtain ⟨_,ms⟩ := tot.1
    have ew : (fam.dy.width n).val = w := map_at fam.dy.map edge
    subst w
    obtain rfl := (mul_iff (A:=M) (B:=fam.dy.width n)).mp mul
    exact ⟨p,s,mp,tail,tot,by rw [map_at ms e]; exact hit⟩
  rintro ⟨p,s,mp,tail,tot,hit⟩
  obtain ⟨_,ms⟩ := tot.1
  exact ⟨p,s,_,_,_,(fam.space _).mpr mp,tail,(raw_length_totals fam.lengths mp).mpr tot,
    (ms.2 _ mk).2,(fam.dy.map.2 _ n.num).2,(mul_iff (A:=M) (B:=fam.dy.width n)).mpr rfl,hit⟩

theorem BoxFamily.no_overflow (hm : 0 < M) (mk : V.mem k V.omega) :
    ∀ n, V.mem n V.omega → ¬ TailOverflow V P R d h M.val k n := by
  obtain ⟨b,mb,bd⟩ := fam.sched.bounded mk
  have inside (n) (mn : V.mem n V.omega) (bad : TailOverflow V P R d h M.val k n) :
      V.mem n b := by
    obtain ⟨p,s,mp,tail,tot,hit⟩ := (fam.over_iff ⟨n,mn⟩ mk).mp bad
    by_contra no
    let B : N V := ⟨b,mb⟩
    let A : N V := ⟨n,mn⟩
    have sub := N.sub.mp (le_of_not_gt (fun h : A < B => no (N.lt.mp h)))
    have eq := unfilled_prefix fam.catalog fam.lengths tot mk (by
      intro i mi
      rcases tail _ _ (mp.2 _ (V.omega_ord.1 _ mk _ mi)).2 with ⟨j,jn,co⟩|⟨eq,_⟩
      · exact (jn (sub _ (bd i j mi (fam.active co).2.2.2.1))).elim
      exact eq)
    rw [eq] at hit
    exact V.laws.empty_spec _ hit
  intro i mi bad
  obtain ⟨T,r⟩ := V.cut b (push P (push R (push d (push h (push M.val (V.env k))))))
    (fun z => TailOverflow V (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 0))
    (dTailOverflow V 1 2 3 4 5 6 0)
  have fail (j) (mj : V.mem j V.omega) (h' : TailOverflow V P R d h M.val k j) :
      V.mem j T := (r _).mpr ⟨inside _ mj h',h'⟩
  obtain ⟨j,mj,tj,last⟩ := bounded_last V T mb ⟨i,inside i mi bad,fail i mi bad⟩
  let n : N V := ⟨j,V.omega_ord.1 _ mb _ mj⟩
  obtain ⟨p,s,mp,tail,tot,hit⟩ := (fam.over_iff n mk).mp ((r j).mp tj).2
  obtain ⟨q,w,mq,rest,cs⟩ := fam.tail (V.succ j)
  refine fam.tail_step hm n.num mk mp tail tot mq rest cs ?_ hit
  intro high
  have step : TailOverflow V P R d h M.val k (V.succ j) := by
    have eq : (n+1).val = V.succ j := next_val n
    rw [← eq] at rest ⊢
    exact (fam.over_iff (n+1) mk).mpr ⟨q,w,mq,rest,cs,high⟩
  have sn := V.laws.infinity.1.2 _ n.num
  exact last _ (inside _ sn step) (fail _ sn step) ((V.mem_succ _ _).mpr (.inr rfl))

theorem BoxFamily.ceiling (hm : 0 < M) (mp : V.Map p V.omega J)
    (tail : TailRecipe V P V.empty p) (tot : Totals V h p s) :
    PrefixCeiling V s (frac 1 M) := by
  obtain ⟨_,ms⟩ := tot.1
  intro k v mk e hit
  refine fam.no_overflow hm mk _ (0:N V).num ((fam.over_iff 0 mk).mpr ⟨p,s,mp,tail,tot,?_⟩)
  rw [fam.dy.start,mul_one,map_at ms e]
  exact hit

end
end IU11122
