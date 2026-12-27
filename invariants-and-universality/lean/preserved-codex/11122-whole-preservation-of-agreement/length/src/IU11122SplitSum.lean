import IU11122ClippedRecipes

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

def SplitSum (V : ZFCModel.{0}) (x y z : V.obj) :=
  ∃ a b d : N V, 0 < d ∧ Weight a d x ∧ Weight b d y ∧ Weight (a+b) d z

theorem dSplitSum (V : ZFCModel.{0}) (x y z : Nat) :
    V.D (fun s => SplitSum V (s x) (s y) (s z)) := by
  have raw : V.D (fun s => ∃ a b d c, V.mem a V.omega ∧ V.mem b V.omega ∧
      V.mem d V.omega ∧ d ≠ V.empty ∧ NatAdd V.toSets a b c ∧
      (∀ q, V.mem q (s x) ↔ Low V a d q) ∧ (∀ q, V.mem q (s y) ↔ Low V b d q) ∧
      (∀ q, V.mem q (s z) ↔ Low V c d q)) := by
    repeat' first | apply codeNatAdd | apply dLow | apply D.both | apply D.some | apply D.iff | apply D.neg | apply D.every | apply D.atom | apply liftatom | apply lifteq | apply tIndex | apply tOmega | apply tEmpty
  apply raw.congr
  intro s
  constructor
  · rintro ⟨a,b,d,c,ma,mb,md,hd,ad,u,v,w⟩
    let i : N V := ⟨a,ma⟩
    let j : N V := ⟨b,mb⟩
    obtain rfl := (add_iff (A:=i) (B:=j)).mp ad
    exact ⟨i,j,⟨d,md⟩,N.pos.mpr hd,u,v,w⟩
  rintro ⟨a,b,d,hd,u,v,w⟩
  exact ⟨_,_,_,_,a.num,b.num,d.num,N.pos.mp hd,plus_spec _ _,u,v,w⟩

theorem split_initial : SplitSum V V.empty V.empty V.empty := by
  have w := zero_length (N.one_pos (V:=V))
  exact ⟨0,0,1,N.one_pos,w,w,by rw [zero_add]; exact w⟩

theorem split_rotate (a : SplitSum V x y z) : SplitSum V y x z := by
  obtain ⟨i,j,d,hd,h,g,w⟩ := a
  exact ⟨j,i,d,hd,g,h,by rw [add_comm]; exact w⟩

theorem weight_sum_determined (hd : 0 < D) (a : Weight A D x) (b : Weight B D y)
    (cz : Cut V.toSets z) (ad : Add V.toSets x y z) : Weight (A+B) D z := by
  obtain ⟨t,h⟩ := low_set (A+B) D
  rw [charge_add_unique (weight_cut hd a) (weight_cut hd b) cz
    (weight_cut hd h) ad (weight_add hd a b h)]
  exact h

theorem split_more (a : SplitSum V x y z)
    (wt : Weight K E t) (he : 0 < E)
    (cu : Cut V.toSets u) (cw : Cut V.toSets w)
    (ax : Add V.toSets x t u) (az : Add V.toSets z t w) :
    SplitSum V u y w := by
  obtain ⟨i,j,d,hd,l,r,s⟩ := a
  have sw := (weight_scale he hd).mpr wt
  rw [mul_comm E d] at sw
  have cd := times_pos hd he
  refine ⟨i*E+K*d,j*E,d*E,cd,weight_sum_determined cd ((weight_scale hd he).mpr l) sw cu ax,
    (weight_scale hd he).mpr r,?_⟩
  rw [show i*E+K*d+j*E=(i+j)*E+K*d by ring]
  exact weight_sum_determined cd ((weight_scale hd he).mpr s) sw cw az

theorem split_bound (a : SplitSum V x y z) (hm : 0 < M)
    (sx : ¬ V.mem (frac 1 (M+M)) x) (sy : ¬ V.mem (frac 1 (M+M)) y) :
    ¬ V.mem (frac 1 M) z := by
  obtain ⟨i,j,d,hd,l,r,s⟩ := a
  have le {i : N V} {x : V.obj} (h : Weight i d x) (no : ¬ V.mem (frac 1 (M+M)) x) :
      i*(M+M) ≤ 1*d := le_of_not_gt fun lt => no ((h _).mpr
        ⟨positive N.one_pos (double_pos hm),(frac_lt (double_pos hm) hd).mpr lt⟩)
  intro mz
  have lt := (frac_lt (A:=1) (C:=i+j) hm hd).mp ((s _).mp mz).2
  have p := add_lt_add lt lt
  rw [show (i+j)*M+(i+j)*M=i*(M+M)+j*(M+M) by ring] at p
  exact p.not_ge (add_le_add (le l sx) (le r sy))

theorem add_no_charge (a : Add V.toSets x V.empty z) : x=z := by
  rcases a with ⟨e,h⟩|⟨_,e⟩|⟨_,no,_⟩
  · exact e.trans h
  · exact e
  exact (no rfl).elim

theorem length_rational (len : LengthGraph V J h) (mi : V.mem i J) :
    ∃ a b : N V, 0 < b ∧ Weight a b (V.app h i) := by
  rcases len.2 i mi with ⟨_,eq⟩|⟨_,_,_,_,a,b,c,d,k,hb,hd,_,w⟩
  · rw [eq]
    exact ⟨_,_,N.one_pos,zero_length N.one_pos⟩
  exact ⟨_,_,times_pos hb hd,w⟩

end
end IU11122
