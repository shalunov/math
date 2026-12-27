import IU11122RectangleProduct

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

theorem rect_cut (cx : Cut V.toSets x) (cy : Cut V.toSets y)
    (h : RectProduct V x y z) : Cut V.toSets z := by
  obtain ⟨p,hp,no⟩ := cx.1
  obtain ⟨q,hq,no'⟩ := cy.1
  obtain ⟨a,b,ha,hb,rfl⟩ := read_pos hp
  obtain ⟨c,d,hc,hd,rfl⟩ := read_pos hq
  refine ⟨⟨_,positive (times_pos ha hc) (times_pos hb hd),?_⟩,?_,?_⟩
  · intro hit
    obtain ⟨i,j,hi,hj,mi,mj⟩ := (rect_fraction cx cy h (times_pos ha hc) (times_pos hb hd)).mp hit
    have lo := strict_cross cx hj hb mi no ha
    have up := strict_cross cy (times_pos (times_pos hb hd) hi) hd mj no' hc
    exact up.not_ge (by
      rw [show c*(b*d*i)=i*b*(c*d) by ring,show a*c*j*d=a*j*(c*d) by ring]
      exact (times_lt lo (times_pos hc hd)).le)
  · intro r mr
    obtain ⟨pr,a,b,t,ma,mb,prod,lt⟩ := (h _).mp mr
    obtain ⟨s,ps,rs,st⟩ := rate_between pr (lt_pos pr lt) lt
    exact ⟨pr,s,(h _).mpr ⟨ps,a,b,t,ma,mb,prod,st⟩,rs⟩
  intro r t pr ht rt
  obtain ⟨pt,a,b,u,ma,mb,prod,lt⟩ := (h _).mp ht
  exact (h _).mpr ⟨pr,a,b,u,ma,mb,prod,rate_trans pr pt (lt_pos pt lt) rt lt⟩

theorem rect_member (cx : Cut V.toSets x) (cy : Cut V.toSets y)
    (h : RectProduct V x y z) (hb : 0 < B) (hd : 0 < D)
    (mx : V.mem (frac A B) x) (my : V.mem (frac C D) y) :
    V.mem (frac (A*C) (B*D)) z := by
  have ha := frac_pos_left (cx.2.1 _ mx).1
  have hc := frac_pos_left (cy.2.1 _ my).1
  refine (rect_fraction cx cy h (times_pos ha hc) (times_pos hb hd)).mpr
    ⟨A,B,ha,hb,mx,?_⟩
  exact (repeated_threshold cy (times_pos (times_pos ha hc) hb)
    (times_pos (times_pos hb hd) ha) hc hd (by ring)).mpr my

theorem rect_empty_right (h : RectProduct V x V.empty z) : z = V.empty := by
  apply empty_bound
  intro r mr
  obtain ⟨_,_,_,_,_,m,_⟩ := (h _).mp mr
  exact (V.laws.empty_spec _ m).elim

theorem rect_ne (cx : Cut V.toSets x) (cy : Cut V.toSets y)
    (h : RectProduct V x y z) (nx : x ≠ V.empty) (ny : y ≠ V.empty) : z ≠ V.empty := by
  obtain ⟨p,hp⟩ := inhabited_of_ne (V:=V) nx
  obtain ⟨q,hq⟩ := inhabited_of_ne (V:=V) ny
  obtain ⟨_,_,_,hb,rfl⟩ := read_pos (cx.2.1 _ hp).1
  obtain ⟨_,_,_,hd,rfl⟩ := read_pos (cy.2.1 _ hq).1
  exact nonempty_set (M:=V) (rect_member cx cy h hb hd hp hq)

theorem rect_common (cm : Cut V.toSets w) (cx : Cut V.toSets x) (cy : Cut V.toSets y)
    (du : RectProduct V w x u) (dv : RectProduct V w y v)
    (pa : 0 < A) (pd : 0 < D) (pe : 0 < E) (ph : 0 < B)
    (mu : V.mem (frac A D) u) (mv : V.mem (frac E B) v) :
    ∃ i j : N V, 0 < i ∧ 0 < j ∧ V.mem (frac i j) w ∧
      V.mem (frac (A*j) (D*i)) x ∧ V.mem (frac (E*j) (B*i)) y := by
  obtain ⟨i,j,pi,pj,no,hx⟩ := (rect_fraction cm cx du pa pd).mp mu
  obtain ⟨k,l,pk,pl,no',hy⟩ := (rect_fraction cm cy dv pe ph).mp mv
  rcases le_total (j*k) (l*i) with le|le
  · exact ⟨_,_,pi,pj,no,hx,division_shrink cy pe ph pj pi pk le hy⟩
  exact ⟨_,_,pk,pl,no',division_shrink cx pa pd pl pk pi le hx,hy⟩

end
end IU11122
