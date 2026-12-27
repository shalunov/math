import MatchReadback

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 4800000
noncomputable section
open ArrayData
variable {D q L b f g W F R P A B C X Y H G J U S T : V}
variable {i j k n m l a x y z t r u v w s p e : V}

/-- Each row index marks a representative within one output class. -/
structure Marked (W F P : V) : Prop where
  ff : M.IsFun P (h.prod W M.N) h.tape
  exact_row : ∀ x i y, M.App P (M.op x i) y ↔
    M.E x W ∧ M.E i M.N ∧ M.E y h.tape ∧ ∃ t, M.App F x t ∧ RowBits h t i y

theorem marked_graph (a : h.TapeLusin W F) : ∃ P, h.Marked W F P := by
  let r := fun p y => ∃ x i t, p = M.op x i ∧ M.App F x t ∧ RowBits h t i y
  have tot (p) (hp : M.E p (h.prod W M.N)) :
      ∃ y, M.E y h.tape ∧ r p y ∧ ∀ v, M.E v h.tape → r p v → v = y := by
    obtain ⟨x,i,hx,hi,rfl⟩ := h.prod_iff.mp hp
    obtain ⟨t,ht,xt,un⟩ := a.ff.2 _ hx
    obtain ⟨y,hy,e⟩ := h.read_row ht hi
    refine ⟨_,hy,⟨x,i,t,rfl,xt,e⟩,?_⟩
    rintro v hv ⟨x',i',t',eq,xt',e'⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
    obtain rfl := un _ xt'
    exact h.row_bits_eq hv hy e' e hi
  obtain ⟨P,ff,p⟩ := h.function _ _ r (by unfold r RowBits Enc; zf_form) tot
  refine ⟨P,ff,fun x i y => ?_⟩
  rw [p,h.op_mem]
  constructor
  · rintro ⟨⟨hx,hi⟩,hy,u,j,t,e,xt,c⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    exact ⟨hx,hi,hy,t,xt,c⟩
  · rintro ⟨hx,hi,hy,t,xt,c⟩
    exact ⟨⟨hx,hi⟩,hy,x,i,t,rfl,xt,c⟩

theorem mark_image (s : h.SingleReading D q L b f g W F) (p : h.Marked W F P)
    (hx : M.E x W) (xu : M.App f x u) (uv : M.App g u v) :
    M.E y v ↔ ∃ i, M.App P (M.op x i) y := by
  obtain ⟨t,_,xt,un⟩ := s.regular.ff.2 _ hx
  obtain ⟨u',v',xu',uv',_,w,fw,row,ls⟩ := s.exact_list _ _ xt
  obtain rfl := h.app_unique s.input xu' xu
  obtain rfl := h.app_unique s.output uv' uv
  rw [ls]
  constructor
  · rintro ⟨i,iy⟩
    obtain ⟨hi,hy⟩ := h.app_mem fw iy
    exact ⟨i,(p.exact_row _ _ _).mpr ⟨hx,hi,hy,_,xt,row i hi _ iy⟩⟩
  · rintro ⟨i,iy⟩
    obtain ⟨_,hi,hy,t',xt',e⟩ := (p.exact_row _ _ _).mp iy
    obtain rfl := un _ xt'
    obtain ⟨z,hz,iz,_⟩ := fw.2 i hi
    obtain rfl := h.row_bits_eq hy hz e (row i hi _ iz) hi
    exact ⟨i,iz⟩

theorem mark_class (d : h.Degrees D q L) (s : h.SingleReading D q L b f g W F)
    (p : h.Marked W F P) (a : h.Representative D q L b f g W R)
    (xr : M.App R x r) :
    (∃ i, M.App P (M.op x i) y) ↔ M.E y h.tape ∧ h.SameDegree r y := by
  obtain ⟨u,v,xu,uv,rv,_⟩ := a.value _ _ xr
  exact (h.mark_image s p (h.app_mem a.regular.ff xr).1 xu uv).symm.trans
    (((d.classes _ _).mp rv).2 _)

theorem mark_cross (d : h.Degrees D q L) (s : h.SingleReading D q L b f g W F)
    (p : h.Marked W F P) (xi : M.App P (M.op x i) u) (yj : M.App P (M.op y j) v)
    (hs : M.E r h.tape) (ht : M.E t h.tape) (sx : M.Flattens b x r) (ty : M.Flattens b y t)
    (st : h.SameDegree r t) : h.SameDegree u v := by
  obtain ⟨R,a⟩ := h.read_representative d s
  obtain ⟨r',_,xr,_⟩ := a.regular.ff.2 _ ((p.exact_row _ _ _).mp xi).1
  obtain ⟨t',_,yt,_⟩ := a.regular.ff.2 _ ((p.exact_row _ _ _).mp yj).1
  obtain ⟨ru,ur⟩ := ((h.mark_class d s p a xr).mp ⟨_,xi⟩).2
  obtain ⟨tv,vt⟩ := ((h.mark_class d s p a yt).mp ⟨_,yj⟩).2
  obtain ⟨rt,tr⟩ := (h.representative_map d a).respects _ _ _ _ _ _ xr yt hs ht sx ty st
  exact ⟨h.turing_trans ur (h.turing_trans rt tv),h.turing_trans vt (h.turing_trans tr ru)⟩

end
end IU872.ZF.Ops.Model
