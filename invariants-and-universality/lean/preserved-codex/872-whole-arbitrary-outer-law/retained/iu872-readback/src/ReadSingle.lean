import ReadCapture

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {I K L f g : V}

def OneOpen (I i P O : V) := ∀ x, M.E x O ↔ M.E x (h.space I h.tape) ∧
  ∃ r, M.App x i r ∧ M.E r P

theorem one_open (si : M.Sub I M.N) (hi : M.E i I) (opn : h.CapOpen P) :
    ∃ O, M.SquareOpen I (h.space I h.tape) O ∧ h.OneOpen I i P O := by
  obtain ⟨O,e⟩ := h.sep (h.space I h.tape)
    (fun x => ∃ r, M.App x i r ∧ M.E r P) (by zf_form)
  refine ⟨O,⟨fun _ v => ((e _).mp v).1,?_⟩,e⟩
  intro x xo
  obtain ⟨hx,r,ir,rp⟩ := (e _).mp xo
  obtain ⟨n,hn,w⟩ := h.whole_eventual opn rp
  obtain ⟨m,hm,nm,im⟩ := h.take_max hn (h.ind.2 _ (si _ hi))
  obtain ⟨K,f,ck,ff,fx,all⟩ := h.take_window si hx hm
  refine ⟨m,K,f,hm,ck,ff,fx,?_⟩
  intro y hy fy
  obtain ⟨t,ht,it,_⟩ := (h.space_iff.mp hy).2 _ hi
  exact (e _).mpr ⟨hy,t,it,w m nm t ht
    (fun _ hj => all y hy fy i _ hi (im _ h.ord_next) hj r t ir it)⟩

theorem one_to_square (si : M.Sub I M.N) (sg : ∀ j, M.E j I ↔ j = i)
    (cap : h.PrefixCap k h.tape P) :
    ∃ O, M.CostCover I (h.space I h.tape) k O ∧ h.OneOpen I i P O := by
  have hi := (sg i).mpr rfl
  obtain ⟨O,opn,eo⟩ := h.one_open si hi (h.cap_open cap)
  refine ⟨O,⟨opn,h.cheap_iff.mpr ?_⟩,eo⟩
  intro n hn K ck B ib
  obtain ⟨F,ef⟩ := h.sep (h.space n M.two)
    (fun a => ∀ t, M.E t h.tape → M.Sub a t → M.E t P) (by unfold Sub; zf_form)
  have price := cap.2.2 n hn F (fun _ => (ef _).trans (and_congr h.space_iff Iff.rfl))
  refine h.dprice_iff.mp (h.match_price (h.df_cells hn ck) (h.df_nat hn)
    (fun x j => x = M.op i j) (by zf_form)
    (fun _ _ _ e g => (h.op_inj.mp (e.symm.trans g)).2)
    (fun _ _ _ e g => e.trans g.symm) (fun _ e => ((ib _).mp e).1) ?_ price)
  intro a y ha fy eq
  obtain ⟨fa,all⟩ := (ib _).mp ha
  refine (ef _).mpr ⟨h.space_iff.mpr fy,?_⟩
  intro t ht yt
  obtain ⟨x,fx,xt⟩ := h.const_fun I ht
  have ax : M.Matches a x := by
    intro j l v av
    have hk := (h.app_mem (h.space_iff.mp fa) av).1
    obtain ⟨j',l',jj,_,ll,e⟩ := (ck _).mp hk
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    obtain rfl := (sg _).mp jj
    exact ⟨t,xt _ jj,yt _ ((eq _ _ hk ll rfl v).mp av)⟩
  obtain ⟨_,u,iu,up⟩ := (eo _).mp (all _ (h.space_iff.mpr fx) ax)
  exact h.app_unique fx iu (xt _ hi) ▸ up

theorem square_to_one (si : M.Sub I M.N) (sg : ∀ j, M.E j I ↔ j = i)
    (co : M.CostCover I (h.space I h.tape) k O) :
    ∃ P, h.PrefixCap k h.tape P ∧ h.OneOpen I i P O := by
  have hi := (sg i).mpr rfl
  obtain ⟨P,ep⟩ := h.sep h.tape (fun r => ∃ x, M.E x O ∧ M.App x i r) (by zf_form)
  have eo : h.OneOpen I i P O := by
    intro x
    constructor
    · intro xo
      have hx := co.1.1 _ xo
      obtain ⟨r,hr,ir,_⟩ := (h.space_iff.mp hx).2 _ hi
      exact ⟨hx,r,ir,(ep _).mpr ⟨hr,x,xo,ir⟩⟩
    · rintro ⟨hx,r,ir,rp⟩
      obtain ⟨_,y,yo,yr⟩ := (ep _).mp rp
      have fx := h.space_iff.mp hx
      have eq : x = y := by
        apply h.fun_ext fx (h.space_iff.mp (co.1.1 _ yo))
        intro j hj t jt
        obtain rfl := (sg _).mp hj
        exact h.app_unique fx ir jt ▸ yr
      exact eq.symm ▸ yo
  have opn : h.CapOpen P := by
    refine h.cap_near (fun _ e => ((ep _).mp e).1) ?_
    intro r rp
    obtain ⟨_,x,xo,xr⟩ := (ep _).mp rp
    obtain ⟨n,hn,w⟩ := h.take_neighborhood co.1 xo
    refine ⟨n,hn,?_⟩
    intro t ht same
    obtain ⟨y,fy,yt⟩ := h.const_fun I ht
    refine (ep _).mpr ⟨ht,y,w _ (h.space_iff.mpr fy) ?_,yt _ hi⟩
    intro a j ha _ hj u v xu yv
    obtain rfl := (sg _).mp ha
    obtain rfl := h.app_unique (h.space_iff.mp (co.1.1 _ xo)) xr xu
    obtain rfl := h.app_unique fy (yt _ ha) yv
    exact same _ hj
  refine ⟨P,⟨opn.1,opn.2,?_⟩,eo⟩
  intro n hn B eb
  obtain ⟨m,hm,nm,im⟩ := h.take_max hn (h.ind.2 _ (si _ hi))
  obtain ⟨K,ck⟩ := h.cells_exist I m
  obtain ⟨F,ef⟩ := h.inside_exists (h.space K M.two) (h.space I h.tape) O
  have price := h.dprice_iff.mpr (h.cheap_iff.mp co.2 _ hm _ ck _ ef)
  refine h.match_price (h.df_nat hn) (h.df_cells hm ck)
    (fun j x => x = M.op i j) (by zf_form) (fun _ _ _ e g => e.trans g.symm)
    (fun _ _ _ e g => (h.op_inj.mp (e.symm.trans g)).2)
    (fun _ e => h.space_iff.mpr ((eb _).mp e).1) ?_ price
  intro a f ha ff eq
  obtain ⟨fa,all⟩ := (eb _).mp ha
  refine (ef _).mpr ⟨h.space_iff.mpr ff,?_⟩
  intro x hx fx
  obtain ⟨t,ht,it,_⟩ := (h.space_iff.mp hx).2 _ hi
  refine (eo _).mpr ⟨hx,t,it,all t ht ?_⟩
  intro z az
  obtain ⟨j,v,hj,_,rfl⟩ := fa.1 _ az
  have e := (ck _).mpr ⟨i,j,hi,im _ h.ord_next,nm _ hj,rfl⟩
  obtain ⟨u,iu,uv⟩ := fx i j v ((eq _ _ hj e rfl v).mp az)
  exact h.app_unique (h.space_iff.mp hx) iu it ▸ uv

end
end IU872.ZF.Ops.Model

