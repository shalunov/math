import IU11121TensorLower
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

def Parallel (V : ZFCModel.{0}) (x p q a d e : V.obj) :=
  ∀ o, V.mem o e ↔ V.mem o x ∧ V.mem (V.app p o) a ∧ V.mem (V.app q o) d

variable {b' c' f' g' : V.obj}
variable (P : Data V j x b c f g) (Q : Data V i y b' c' f' g')
    (Lx : Lens V j x i y h p) (Ly : Lens V j x i y l q)
    (apart : ApartAxes V i h l)
include P Q Lx Ly apart

theorem axis_scaled (ha : V.mem a b') (hd : V.mem d b') (he : V.mem e b)
    (me : Parallel V x p q a d e) (hm : 0 < M) (hl : 0 < L) :
    cost V g' a M * cost V g' d M * L ≤ cost V g e (M*M*L) + 1 := by
  unfold cost
  rcases below_grid (Q.cut ha) hm with z|qa
  · rw [z,zero_mul,zero_mul]; exact N.nonneg _
  rcases below_grid (Q.cut hd) hm with z|qd
  · rw [z,mul_zero,zero_mul]; exact N.nonneg _
  let K := loss V + 1
  have hk : 0 < K := next_pos _
  have mm := times_pos (times_pos hm hm) hl
  have hN := times_pos (times_pos hm hm) (times_pos hl hk)
  obtain ⟨r,v,rc,qr,dv,lv⟩ := Q.approx_field ha qa hN
  obtain ⟨s,w,sc,qs,dw,lw⟩ := Q.approx_field hd qd hN
  obtain ⟨t,pt⟩ := project_event (V := V) Lx.mp v
  obtain ⟨u,pu⟩ := project_event (V := V) Ly.mp w
  obtain ⟨ht,et⟩ := Lx.law P Q (Q.diff (Q.field rc) ha dv) pt
  obtain ⟨hu,eu⟩ := Ly.law P Q (Q.diff (Q.field sc) hd dw) pu
  obtain ⟨a',pa⟩ := project_event (V := V) Lx.mp r
  obtain ⟨d',pd⟩ := project_event (V := V) Ly.mp s
  obtain ⟨e',cap⟩ := intersection V.laws a' d'
  obtain ⟨he',lo⟩ := axis_finite P Q Lx Ly apart rc sc (e := e')
    (by intro o; rw [cap,pa,pd]; tauto) qr qs hm (times_pos hl hk)
  obtain ⟨j',hj,un⟩ := event_cup P.alg ht hu
  have bound := P.cover_cost hj he he' (by
    intro o; rw [cap,pa,pd,un,pt,pu,dv,dw,me]; tauto) hN
  have small := P.union_bound ht hu un hN
  unfold cost at *
  rw [et,eu] at small
  have high := (rescale (P.cut he) mm hk).2
  rw [mul_assoc (M*M)] at high
  rw [← mul_assoc _ L K] at lo
  apply le_of_not_gt
  intro bad
  have lower := (gap_scale bad (loss V)).trans_le lo
  unfold K loss at *
  grind only

theorem axis_grid (ha : V.mem a b') (hd : V.mem d b') (he : V.mem e b)
    (me : Parallel V x p q a d e) (hm : 0 < M) :
    cost V g' a M * cost V g' d M ≤ cost V g e (M*M) + 1 := by
  simpa using axis_scaled P Q Lx Ly apart ha hd he me hm N.one_pos

end
end IU11121.ProductSpace
