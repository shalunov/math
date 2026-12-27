import DyadicCompact
import DyadicPrice

/-!
An internally indexed union of square opens admits a uniform finite
refinement on any bank of cylinders already contained in the union.
The cut-off bounds both the open indices and the sizes of the windows.
-/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {I W O n K B m L w z f y : V}
set_option maxHeartbeats 3000000

private theorem refinement_cells (hk : M.Cells I n K) (hl : M.Cells I m L)
    (nm : M.Sub n m) : M.Sub K L := by
  intro t ht
  obtain ⟨i,j,hi,ni,nj,e⟩ := (hk _).mp ht
  exact (hl t).mpr ⟨i,j,hi,nm _ ni,nm _ nj,e⟩

include h in
private theorem refinement_bound (hn : M.E n M.N) (hm : M.E m M.N) :
    ∃ b, M.E b M.N ∧ M.Sub n b ∧ M.Sub m b := by
  rcases h.compare_nat hn hm with e | e
  · exact ⟨m,hm,(h.nat_props hm).2 n e,fun _ a => a⟩
  · rcases h.succ.mp e with e | rfl
    · exact ⟨n,hn,fun _ a => a,(h.nat_props hn).2 m e⟩
    · exact ⟨_,hm,fun _ a => a,fun _ a => a⟩

/-- If two arrays agree on the window, every smaller assignment matches
the first array exactly when it matches the second. -/
private theorem refinement_agree (hk : M.Cells I n K) (nm : M.Sub n m)
    (ff : M.IsFun f K M.two) (hz : M.E z (h.space I h.tape)) (hw : M.E w (h.space I h.tape))
    (agree : ∀ i j, M.E i I → M.E i m → M.E j m →
      ∀ t u, M.App z i t → M.App w i u → ∀ v, M.App t j v ↔ M.App u j v) :
    M.Matches f z ↔ M.Matches f w := by
  have coord {i j v} (a : M.App f (M.op i j) v) : M.E i I ∧ M.E i m ∧ M.E j m := by
    obtain ⟨i',j',hi,ni,nj,e⟩ := (hk _).mp (h.app_mem ff a).1
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    exact ⟨hi,nm _ ni,nm _ nj⟩
  constructor
  · intro matchZ i j v a
    obtain ⟨hi,mi,mj⟩ := coord a
    obtain ⟨t,zt,tv⟩ := matchZ _ _ _ a
    obtain ⟨u,_,wu,_⟩ := (h.space_iff.mp hw).2 _ hi
    exact ⟨u,wu,(agree _ _ hi mi mj _ _ zt wu _).mp tv⟩
  · intro matchW i j v a
    obtain ⟨hi,mi,mj⟩ := coord a
    obtain ⟨u,wu,uv⟩ := matchW _ _ _ a
    obtain ⟨t,_,zt,_⟩ := (h.space_iff.mp hz).2 _ hi
    exact ⟨t,zt,(agree _ _ hi mi mj _ _ zt wu _).mpr uv⟩

/-- Compatible restrictions of a single array are nested when their
domains are nested. -/
private theorem refinement_sub (hk : M.Cells I n K) (kl : M.Sub K L)
    (ff : M.IsFun f K M.two) (fy : M.IsFun y L M.two)
    (hw : M.E w (h.space I h.tape)) (fw : M.Matches f w) (yw : M.Matches y w) :
    M.Sub f y := by
  intro e he
  obtain ⟨p,v,kp,_,rfl⟩ := ff.1 _ he
  obtain ⟨i,j,_,_,_,rfl⟩ := (hk p).mp kp
  obtain ⟨b,_,yb,_⟩ := fy.2 _ (kl _ kp)
  obtain ⟨t,wt,tv⟩ := fw i j v he
  obtain ⟨u,wu,ub⟩ := yw _ _ _ yb
  have arr := h.space_iff.mp hw
  obtain rfl := h.app_unique arr wt wu
  obtain rfl := h.app_unique (h.space_iff.mp (h.app_mem arr wt).2) tv ub
  exact yb

/-- All extensions of all assignments in B are certified by individual
members of W on one common internally finite window. -/
theorem dyadic_refine (sub : M.Sub I M.N)
    (opens : ∀ i U, M.E i M.N → M.App W i U → M.SquareOpen I (h.space I h.tape) U)
    (un : ∀ z, M.E z O ↔ ∃ i U, M.E i M.N ∧ M.App W i U ∧ M.E z U)
    (hn : M.E n M.N) (hk : M.Cells I n K)
    (hb : M.Inside (h.space K M.two) (h.space I h.tape) O B) :
    ∃ m L F, M.E m M.N ∧ M.Sub K L ∧ M.Cells I m L ∧
      M.DBank (h.space L M.two) (h.space I h.tape) W m M.zero F ∧
      ∀ x y, M.E x B → M.IsFun y L M.two → M.Sub x y → M.E y F := by
  apply Classical.byContradiction
  intro no
  let R := h.space I h.tape
  let P := fun m w => M.Sub n m → ∃ L x y, M.Cells I m L ∧ M.E x B ∧
    M.IsFun y L M.two ∧ M.Sub x y ∧ M.Matches y w ∧
    ¬ ∃ i U, M.E i m ∧ M.App W i U ∧ ∀ z, M.E z R → M.Matches y z → M.E z U
  have fo : M.FO (fun t : V × V => P t.1 t.2) := by
    unfold P Cells Sub IsFun Matches
    zf_form
  have often (m) (hm : M.E m M.N) : ∃ w, M.E w R ∧ P m w := by
    by_cases nm : M.Sub n m
    · obtain ⟨L,hl⟩ := h.cells_exist I m
      obtain ⟨F,bank⟩ := h.dbank_exists (h.space L M.two) R W m M.zero
      apply Classical.byContradiction
      intro none
      refine no ⟨m,L,F,hm,refinement_cells hk hl nm,hl,bank,?_⟩
      intro x y xb fy xy
      refine (bank _).mpr ⟨h.space_iff.mpr fy,?_⟩
      apply Classical.byContradiction
      intro uncertified
      obtain ⟨w,hw,yw⟩ := h.extend_cell hm hl fy
      refine none ⟨w,hw,fun _ => ⟨L,x,y,hl,xb,fy,xy,yw,?_⟩⟩
      rintro ⟨i,U,im,iu,cyl⟩
      exact uncertified ⟨i,U,im,h.empty,iu,cyl⟩
    · obtain ⟨t,ft,_⟩ := h.const_fun M.N h.zero_bit
      obtain ⟨w,fw,_⟩ := h.const_fun I (show M.E t h.tape from h.space_iff.mpr ft)
      exact ⟨w,h.space_iff.mpr fw,fun e => (nm e).elim⟩
  obtain ⟨z,hz,close⟩ := h.dyadic_compact sub P fo often
  -- At the original window the limit still belongs to a cylinder in B.
  have zo : M.E z O := by
    obtain ⟨m,w,_,nm,hw,bad,agree⟩ := close n hn
    obtain ⟨_,x,_,_,xb,_,xy,yw,_⟩ := bad nm
    obtain ⟨fx,cyl⟩ := (hb _).mp xb
    apply cyl z hz
    apply (h.refinement_agree hk (fun _ e => e) (h.space_iff.mp fx) hz hw agree).mpr
    exact fun i j v a => yw i j v (xy _ a)
  obtain ⟨i,U,hi,iu,zu⟩ := (un z).mp zo
  obtain ⟨l,A,f,hl,ha,ff,fz,cyl⟩ := (opens i U hi iu).2 z zu
  -- At a later window the chosen open certifies the alleged counterexample.
  obtain ⟨a,hai,na,la⟩ := h.refinement_bound hn hl
  obtain ⟨b,hb',ab,ib⟩ := h.refinement_bound hai (h.ind.2 _ hi)
  obtain ⟨m,w,_,bm,hw,bad,agree⟩ := close b hb'
  obtain ⟨L,_,y,hL,_,fy,_,yw,fail⟩ := bad (fun _ e => bm _ (ab _ (na _ e)))
  have lb : M.Sub l b := fun _ e => ab _ (la _ e)
  have fw := (h.refinement_agree ha lb ff hz hw agree).mp fz
  have al := refinement_cells ha hL (fun _ e => bm _ (lb _ e))
  have fy' := h.refinement_sub ha al ff fy hw fw yw
  refine fail ⟨i,U,bm _ (ib _ h.ord_next),iu,?_⟩
  intro t ht yt
  exact cyl t ht (fun p q v e => yt p q v (fy' _ e))

end IU872.ZF.Ops.Model
