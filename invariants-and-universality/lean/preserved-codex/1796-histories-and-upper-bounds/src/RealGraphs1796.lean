import CutOperations1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R T x y : M.obj} {op : Radius M → Radius M → Radius M → Prop}

theorem image_cut (q : Fractions M Q) (u : UpperCut M Q x) (v : UpperCut M Q y)
    (t : FracOp M T op) (total : ∀ a b, ∃ c, op a b c) :
    ∃ z, UpperCut M Q z ∧ ∀ w, M.mem w z ↔ M.mem w Q ∧ OpenImage M Q T x y w := by
  obtain ⟨z,h⟩ := M.cut Q (push Q (push T (push x (M.env y))))
    (fun s => OpenImage M (s 1) (s 2) (s 3) (s 4) (s 0)) (by apply dImage)
  change ∀ w, M.mem w z ↔ M.mem w Q ∧ OpenImage M Q T x y w at h
  have eq (r : Radius M) := (h (frac r)).trans
    ((and_iff_right (q.has r)).trans (open_image_iff q u v t r))
  refine ⟨z,⟨fun _ e => ((h _).mp e).1,?_,?_,?_⟩,h⟩
  · obtain ⟨a,ha⟩ := u.finite
    obtain ⟨b,hb⟩ := v.finite
    obtain ⟨c,p⟩ := total a b
    obtain ⟨r,l⟩ := greater_fraction c
    exact ⟨r,(eq r).mpr ⟨a,b,c,ha,hb,p,l⟩⟩
  · intro r s l e
    obtain ⟨a,b,c,m,n,p,d⟩ := (eq r).mp e
    exact (eq s).mpr ⟨a,b,c,m,n,p,d.right l⟩
  · intro r e
    obtain ⟨a,b,c,m,n,p,d⟩ := (eq r).mp e
    obtain ⟨s,i,j⟩ := d.between
    exact ⟨s,j,(eq s).mpr ⟨a,b,c,m,n,p,i⟩⟩

theorem real_graph (q : Fractions M Q) (r : CutLine M Q R) (t : FracOp M T op)
    (total : ∀ a b, ∃ c, op a b c) : ∃ f, RealOp M Q R f op := by
  obtain ⟨P,p⟩ := M.cartesian R R
  obtain ⟨H,h⟩ := M.relate P R (push Q (M.env T))
    (fun s => ∃ x y, s 0 = M.ordered x y ∧
      ∀ w, M.mem w (s 1) ↔ M.mem w (s 2) ∧ OpenImage M (s 2) (s 3) x y w)
    (by repeat first | apply dImage | apply D.atom | apply D.some | apply D.both |
          apply D.every | apply D.iff | apply D.orderedEq)
  change M.Rel P R H (fun c z => ∃ x y, c = M.ordered x y ∧
    ∀ w, M.mem w z ↔ M.mem w Q ∧ OpenImage M Q T x y w) at h
  obtain ⟨f,m,d⟩ := ZFCModel.select h (fun a ha => by
    obtain ⟨x,y,hx,hy,rfl⟩ := (p _).mp ha
    obtain ⟨z,v,k⟩ := image_cut q ((r _).mp hx) ((r _).mp hy) t total
    exact ⟨z,(r _).mpr v,x,y,rfl,k⟩)
  refine ⟨f,q,⟨P,p,m⟩,?_⟩
  intro x y hx hy w
  obtain ⟨i,j,e,a⟩ := d _ (prod_hit p hx hy)
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  exact (a _).trans ((and_iff_right (q.has w)).trans
    (open_image_iff q ((r _).mp hx) ((r _).mp hy) t w))

theorem positive_reals (M : ZFCModel.{0}) (gch : M.GCH) :
    ∃ Q R plus times, Fractions M Q ∧ CutLine M Q R ∧ Below M R ∧ M.mem Q R ∧
      RealOp M Q R plus Radius.sum ∧ RealOp M Q R times Times ∧
      (∀ x y, M.mem x R → M.mem y R → M.sub y x ∨ M.sub x y) ∧
      ∀ A, M.sub A R → (∃ y, M.mem y R ∧ ∀ z, M.mem z A → M.sub y z) →
        ∃ x, M.mem x R ∧ CutSup M Q A x := by
  obtain ⟨Q,q,size⟩ := fractions M
  obtain ⟨R,r⟩ := upper_line q
  obtain ⟨⟨S,s⟩,⟨T,t⟩⟩ := frac_ops q
  obtain ⟨plus,a⟩ := real_graph q r s radius_sum_exists
  obtain ⟨times,b⟩ := real_graph q r t times_exists
  refine ⟨Q,R,plus,times,q,r,line_small gch size r,(r _).mpr (zero_cut q),a,b,
    fun _ _ hx hy => cut_order q ((r _).mp hx) ((r _).mp hy),?_⟩
  rintro A u ⟨y,h,k⟩
  obtain ⟨x,hx⟩ := cut_sup q ((r _).mp h) (fun _ v => (r _).mp (u _ v)) k
  exact ⟨x,(r _).mpr hx.1,hx⟩

end IU1796.History
