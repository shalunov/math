import ReadObstruction

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {I K L f g : V}

variable {q W R p : V}
open ArrayData

theorem row_bits_eq (hx : M.E x h.tape) (hy : M.E y h.tape)
    (e : RowBits h t i x) (d : RowBits h t i y) (hi : M.E i M.N) : x = y := by
  apply h.fun_ext (h.space_iff.mp hx) (h.space_iff.mp hy)
  intro j hj b jb
  obtain ⟨k,_,a,_⟩ := h.pair_table_total hi hj
  exact (d j k a b).mpr ((e j k a b).mp jb)

theorem read_coordinate (reg : h.TapeLusin W F) (hi : M.E i M.N) :
    ∃ R, h.TapeLusin W R ∧ ∀ x y, M.App R x y → ∃ t, M.App F x t ∧ RowBits h t i y := by
  let p := fun x y => ∃ t, M.App F x t ∧ RowBits h t i y
  have tot (x) (hx : M.E x W) : ∃ y, M.E y h.tape ∧ p x y ∧
      ∀ v, M.E v h.tape → p x v → v = y := by
    obtain ⟨t,ht,a,un⟩ := reg.ff.2 _ hx
    obtain ⟨y,hy,b⟩ := h.read_row ht hi
    refine ⟨y,hy,⟨_,a,b⟩,?_⟩
    rintro v hv ⟨t',a',b'⟩
    obtain rfl := un _ a'
    exact h.row_bits_eq hv hy b' b hi
  obtain ⟨R,fr,er⟩ := h.function W h.tape p (by unfold p RowBits Enc; zf_form) tot
  refine ⟨R,⟨reg.sub,fr,?_⟩,fun _ _ e => ((er _ _).mp e).2.2⟩
  intro k hk
  obtain ⟨O,co,hit,near⟩ := reg.pieces k hk
  refine ⟨O,co,hit,?_⟩
  intro x y n xy xo hn
  obtain ⟨_,_,t,xt,b⟩ := (er _ _).mp xy
  obtain ⟨l,hl,bound⟩ := h.dyadic_window_bound (h.ind.2 _ hi) hn
  obtain ⟨m,hm,all⟩ := near _ _ _ xt xo hl
  refine ⟨m,hm,?_⟩
  intro u v uv uo s j hj a
  obtain ⟨_,_,t',ut,b'⟩ := (er _ _).mp uv
  obtain ⟨r,_,e,_⟩ := h.pair_table_total hi ((h.nat_props hn).1 _ hj)
  exact (b _ _ e a).trans ((all _ _ ut uo s r (bound _ _ h.ord_next hj r e) a).trans
    (b' _ _ e a).symm)

structure Representative (D q L b f g W R : V) : Prop where
  base : M.E b h.tape
  input : M.IsFun f h.tape D
  joins : ∀ r u, M.App f r u → ∃ t, M.Flattens b r t ∧ M.App q t u
  output : M.IsFun g D D
  diffuse : ∀ v, M.E v D → h.TapeFull (fun r => ∀ u, M.App f r u → ¬ M.App g u v)
  regular : h.TapeLusin W R
  value : ∀ r y, M.App R r y → ∃ u v, M.App f r u ∧ M.App g u v ∧ M.App q y v ∧ ¬ M.App L u v

theorem read_representative (d : h.Degrees D q L)
    (read : h.SingleReading D q L b f g W F) :
    ∃ R, h.Representative D q L b f g W R := by
  obtain ⟨R,reg,e⟩ := h.read_coordinate read.regular h.ind.1
  refine ⟨R,read.base,read.input,read.joins,read.output,read.diffuse,reg,?_⟩
  intro r y ry
  obtain ⟨t,rt,row⟩ := e _ _ ry
  have hy := (h.app_mem reg.ff ry).2
  obtain ⟨u,v,ru,uv,no,w,fw,tw,list⟩ := read.exact_list _ _ rt
  obtain ⟨y',hy',wy,_⟩ := fw.2 _ h.ind.1
  obtain rfl := h.row_bits_eq hy hy' row (tw _ h.ind.1 _ wy) h.ind.1
  obtain ⟨z,_,qz⟩ := d.cover.2 _ (h.app_mem read.output uv).2
  obtain ⟨a,_,ya,_⟩ := d.cover.1.2 _ (h.app_mem fw wy).2
  have eq := (d.kernel _ _ _ _ qz ya).mpr
    ((((d.classes _ _).mp qz).2 _).mp ((list _).mpr ⟨_,wy⟩)).2
  exact ⟨_,_,ru,uv,eq.symm ▸ ya,no⟩

/-- This obstruction mentions no array, quotient graph or ultrafilter.
The representative is defined on a conull set of raw tapes. -/
structure DiffuseMap (b W R : V) : Prop where
  base : M.E b h.tape
  regular : h.TapeLusin W R
  respects : ∀ x y u v s t, M.App R x u → M.App R y v →
    M.E s h.tape → M.E t h.tape → M.Flattens b x s → M.Flattens b y t →
    h.SameDegree s t → h.SameDegree u v
  diffuse : ∀ v, M.E v h.tape → h.TapeFull (fun x => ∀ u, M.App R x u → ¬ h.SameDegree u v)
  misses : ∀ x u t, M.App R x u → M.E t h.tape → M.Flattens b x t → ¬ h.TuringLe t u

theorem representative_map (d : h.Degrees D q L)
    (rep : h.Representative D q L b f g W R) : h.DiffuseMap b W R := by
  have join (x s a) (xa : M.App f x a) (hs : M.E s h.tape)
      (e : M.Flattens b x s) : M.App q s a := by
    obtain ⟨s',e',sa⟩ := rep.joins _ _ xa
    exact h.flat_unique (h.tape_sub _ (h.app_mem d.cover.1 sa).1) (h.tape_sub _ hs) e' e ▸ sa
  refine ⟨rep.base,rep.regular,?_,?_,?_⟩
  · intro x y u v s t xu yv hs ht sx ty st
    obtain ⟨a,c,xa,ac,uc,_⟩ := rep.value _ _ xu
    obtain ⟨a',c',ya,ac',vc,_⟩ := rep.value _ _ yv
    obtain rfl := (d.kernel _ _ _ _ (join _ _ _ xa hs sx) (join _ _ _ ya ht ty)).mpr st
    exact (d.kernel _ _ _ _ uc vc).mp (h.app_unique rep.output ac ac')
  · intro v hv k hk
    obtain ⟨a,ha,va,_⟩ := d.cover.1.2 _ hv
    obtain ⟨O,co,all⟩ := rep.diffuse a ha k hk
    refine ⟨O,co,?_⟩
    intro x hx xo u xu same
    obtain ⟨l,c,xl,lc,uc,_⟩ := rep.value _ _ xu
    exact all _ hx xo l xl ((d.kernel _ _ _ _ uc va).mpr same ▸ lc)
  · intro x u t xu ht ft le
    obtain ⟨a,c,xa,ac,uc,no⟩ := rep.value _ _ xu
    exact no ((d.order _ _ _ _ (join _ _ _ xa ht ft) uc).mpr le)

end
end IU872.ZF.Ops.Model

