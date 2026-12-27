import Draw872
import RecIdCone

/-!
Interleaving in the model. Doubling is primitive recursion. The inverse
keeps a round and a side in a single natural number. Both arithmetic
specifications are proved using the internal least relation `Twice`.
-/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model) {x y z w t o : V}

private theorem half_run (u : V)
    (start : ∃ p, M.Enc h.pairTable M.zero M.zero p ∧ M.App u M.zero p)
    (step : ∀ i j p, M.E i M.N → M.E j M.N →
      M.Enc h.pairTable i M.zero p → M.App u j p →
      ∃ q, M.Enc h.pairTable (M.succ i) M.zero q ∧ M.App u (M.succ (M.succ j)) q) :
    ∀ i j, M.Twice i j → ∃ p, M.Enc h.pairTable i M.zero p ∧ M.App u j p := by
  let P := fun i j => ∃ p, M.Enc h.pairTable i M.zero p ∧ M.App u j p
  obtain ⟨d,_,ed⟩ := h.graph M.N M.N P (by unfold P Enc; zf_form)
  have sd : M.Steps d := by
    refine ⟨(ed _ _).mpr ⟨h.ind.1,h.ind.1,start⟩,?_⟩
    intro i j hi hj e
    obtain ⟨_,_,p,a,b⟩ := (ed _ _).mp e
    exact (ed _ _).mpr ⟨h.ind.2 _ hi,h.ind.2 _ (h.ind.2 _ hj),step i j p hi hj a b⟩
  intro i j a
  exact ((ed _ _).mp (a.2.2 d sd)).2.2

/-- Iterate an actual total recursive step graph from an initial value read
at zero. This is an application of the archived indexed trace rule. -/
private theorem rec_iterate {f g a : V} (hf : M.IsFun f M.N M.N ∧ h.TuringLe f o)
    (hg : M.IsFun g M.N M.N ∧ h.TuringLe g o)
    (fa : M.App f M.zero a) :
    ∃ d, (M.IsFun d M.N M.N ∧ h.TuringLe d o) ∧ M.App d M.zero a ∧
      ∀ {i v w}, M.App d i v → M.App g v w → M.App d (M.succ i) w := by
  obtain ⟨r,hr,er⟩ := h.rec_right o
  obtain ⟨rr,hrr,err⟩ := h.rec_comp hr hr
  obtain ⟨s,hs,es⟩ := h.rec_comp hg hrr
  obtain ⟨p,hp,p0,ps⟩ := h.rec_prim hf hs
  obtain ⟨z,hz,ez⟩ := h.rec_zero o
  obtain ⟨u,hu,eu⟩ := h.rec_id o
  obtain ⟨m,hm,em⟩ := h.rec_pair hz hu
  obtain ⟨d,hd,ed⟩ := h.rec_comp hp hm
  have pair {i k} (e : M.Enc h.pairTable M.zero i k) : M.App m i k := by
    have hi := ((h.pairTable_spec _ _ _).mp e).2.1
    exact em (ez _ hi) (eu _ hi) e
  refine ⟨d,hd,?_,?_⟩
  · obtain ⟨k,_,ek,_⟩ := h.pair_table_total h.ind.1 h.ind.1
    exact ed (pair ek) (p0 ek fa)
  · intro i v w iv vw
    obtain ⟨hi,hv⟩ := h.app_mem hd.1 iv
    obtain ⟨k,hk,ek,_⟩ := h.pair_table_total h.ind.1 hi
    obtain ⟨v',_,kv,_⟩ := hp.1.2 _ hk
    obtain rfl := h.app_unique hd.1 iv (ed (pair ek) kv)
    obtain ⟨j,hj,ej,_⟩ := h.pair_table_total hi hv
    obtain ⟨l,_,el,_⟩ := h.pair_table_total h.ind.1 hj
    obtain ⟨k',_,ek',_⟩ := h.pair_table_total h.ind.1 (h.ind.2 _ hi)
    exact ed (pair ek') (ps ek kv ej el (es (err (er el) (er ej)) vw) ek')

/-- Select the first graph at bit 0 and the second at bit 1.
At any other index the same primitive recursion is still total. -/
private theorem rec_select {f g b : V} (hf : M.IsFun f M.N M.N ∧ h.TuringLe f o)
    (hg : M.IsFun g M.N M.N ∧ h.TuringLe g o) (hb : M.IsFun b M.N M.N ∧ h.TuringLe b o) :
    ∃ d, (M.IsFun d M.N M.N ∧ h.TuringLe d o) ∧
      (∀ {i v}, M.App b i M.zero → M.App f i v → M.App d i v) ∧
      (∀ {i v}, M.App b i (M.succ M.zero) → M.App g i v → M.App d i v) := by
  obtain ⟨l,hl,el⟩ := h.rec_left o
  obtain ⟨s,hs,es⟩ := h.rec_comp hg hl
  obtain ⟨p,hp,p0,ps⟩ := h.rec_prim hf hs
  obtain ⟨u,hu,eu⟩ := h.rec_id o
  obtain ⟨m,hm,em⟩ := h.rec_pair hu hb
  obtain ⟨d,hd,ed⟩ := h.rec_comp hp hm
  refine ⟨d,hd,?_,?_⟩
  · intro i v bi fi
    have hi := (h.app_mem hb.1 bi).1
    obtain ⟨k,_,ek,_⟩ := h.pair_table_total hi h.ind.1
    exact ed (em (eu _ hi) bi ek) (p0 ek fi)
  · intro i v bi gi
    have hi := (h.app_mem hb.1 bi).1
    obtain ⟨w,hw,fi,_⟩ := hf.1.2 _ hi
    obtain ⟨k,_,ek,_⟩ := h.pair_table_total hi h.ind.1
    obtain ⟨j,hj,ej,_⟩ := h.pair_table_total h.ind.1 hw
    obtain ⟨a,_,ea,_⟩ := h.pair_table_total hi hj
    obtain ⟨k',_,ek',_⟩ := h.pair_table_total hi (h.ind.2 _ h.ind.1)
    exact ed (em (eu _ hi) bi ek') (ps ek (p0 ek fi) ej ea (es (el ea) gi) ek')

/-- The two columns are actually computable by reading the join at the
primitive recursive addresses 2i and 2i+1. -/
theorem join_proj (hx : M.E x h.tape) (hy : M.E y h.tape) (ht : M.E t h.tape)
    (e : M.Flattens x y t) : h.TuringLe x t ∧ h.TuringLe y t := by
  obtain ⟨z,hz,ez⟩ := h.rec_zero t
  obtain ⟨s,hs,es⟩ := h.rec_succ t
  obtain ⟨ss,hss,ess⟩ := h.rec_comp hs hs
  obtain ⟨d,hd,d0,ds⟩ := h.rec_iterate hz hss (ez _ h.ind.1)
  have sd : M.Steps d := ⟨d0,fun _ _ _ hj ij =>
    ds ij (ess (es _ hj) (es _ (h.ind.2 _ hj)))⟩
  obtain ⟨u,hu,eu⟩ := h.rec_comp hs hd
  have rt : (M.IsFun t M.N M.N ∧ h.TuringLe t t) := ⟨h.space_iff.mp (h.tape_sub _ ht),h.turing_refl _⟩
  obtain ⟨p,hp,ep⟩ := h.rec_comp rt hd
  obtain ⟨q,hq,eq⟩ := h.rec_comp rt hu
  constructor
  · have xp : x = p := by
      apply h.fun_ext (h.space_iff.mp (h.tape_sub _ hx)) hp.1
      intro i hi v a
      obtain ⟨j,b⟩ := h.twice_any hi
      exact ep (b.2.2 d sd) (((e _ _ b).1 _).mp a)
    exact xp.symm ▸ hp.2
  · have yq : y = q := by
      apply h.fun_ext (h.space_iff.mp (h.tape_sub _ hy)) hq.1
      intro i hi v a
      obtain ⟨j,b⟩ := h.twice_any hi
      exact eq (eu (b.2.2 d sd) (es _ b.2.1)) (((e _ _ b).2 _).mp a)
    exact yq.symm ▸ hq.2

/-- Advance (i,0) to (i,1), then (i+1,0). The initial state and all
successor states use exactly the fixed square-shell pairing table. -/
private theorem rec_half (o : V) :
    ∃ u, (M.IsFun u M.N M.N ∧ h.TuringLe u o) ∧ ∀ i j, M.Twice i j →
      (∃ p, M.Enc h.pairTable i M.zero p ∧ M.App u j p) ∧
      (∃ p, M.Enc h.pairTable i (M.succ M.zero) p ∧ M.App u (M.succ j) p) := by
  obtain ⟨z,hz,ez⟩ := h.rec_zero o
  obtain ⟨s,hs,es⟩ := h.rec_succ o
  obtain ⟨w,hw,ew⟩ := h.rec_comp hs hz
  obtain ⟨l,hl,el⟩ := h.rec_left o
  obtain ⟨r,hr,er⟩ := h.rec_right o
  obtain ⟨m,hm,em⟩ := h.rec_comp hs hl
  obtain ⟨a,ha,ea⟩ := h.rec_pair hl hw
  obtain ⟨b,hb,eb⟩ := h.rec_pair hm hz
  obtain ⟨g,hg,g0,g1⟩ := h.rec_select ha hb hr
  obtain ⟨f,hf,ef⟩ := h.rec_pair hz hz
  obtain ⟨c,_,ec,_⟩ := h.pair_table_total h.ind.1 h.ind.1
  obtain ⟨u,hu,u0,us⟩ := h.rec_iterate hf hg (ef (ez _ h.ind.1) (ez _ h.ind.1) ec)
  have next {i j p} (e : M.Enc h.pairTable i M.zero p) (jp : M.App u j p) :
      ∃ q, M.Enc h.pairTable i (M.succ M.zero) q ∧ M.App u (M.succ j) q := by
    obtain ⟨hi,_,hp,_⟩ := (h.pairTable_spec _ _ _).mp e
    obtain ⟨q,_,eq,_⟩ := h.pair_table_total hi (h.ind.2 _ h.ind.1)
    exact ⟨q,eq,us jp (g0 (er e) (ea (el e) (ew (ez _ hp) (es _ h.ind.1)) eq))⟩
  have even := h.half_run u ⟨c,ec,u0⟩ (by
    intro i j p hi _ e jp
    obtain ⟨q,eq,jq⟩ := next e jp
    have hq := (h.app_mem hu.1 jq).2
    obtain ⟨k,_,ek,_⟩ := h.pair_table_total (h.ind.2 _ hi) h.ind.1
    exact ⟨k,ek,us jq (g1 (er eq) (eb (em (el eq) (es _ hi)) (ez _ hq) ek))⟩)
  refine ⟨u,hu,?_⟩
  intro i j d
  obtain ⟨p,ep,jp⟩ := even i j d
  exact ⟨⟨p,ep,jp⟩,next ep jp⟩

/-- Any common oracle for both tapes computes the actual interleaving. -/
theorem join_le (hx : M.E x h.tape) (hy : M.E y h.tape) (ht : M.E t h.tape)
    (e : M.Flattens x y t) (lx : h.TuringLe x o) (ly : h.TuringLe y o) :
    h.TuringLe t o := by
  obtain ⟨u,hu,eu⟩ := h.rec_half o
  obtain ⟨l,hl,el⟩ := h.rec_left o
  obtain ⟨r,hr,er⟩ := h.rec_right o
  obtain ⟨m,hm,em⟩ := h.rec_comp hl hu
  obtain ⟨b,hb,eb⟩ := h.rec_comp hr hu
  have rx : (M.IsFun x M.N M.N ∧ h.TuringLe x o) := ⟨h.space_iff.mp (h.tape_sub _ hx),lx⟩
  have ry : (M.IsFun y M.N M.N ∧ h.TuringLe y o) := ⟨h.space_iff.mp (h.tape_sub _ hy),ly⟩
  obtain ⟨f,hf,ef⟩ := h.rec_comp rx hm
  obtain ⟨g,hg,eg⟩ := h.rec_comp ry hm
  obtain ⟨d,hd,d0,d1⟩ := h.rec_select hf hg hb
  have td : t = d := by
    apply h.fun_ext (h.space_iff.mp (h.tape_sub _ ht)) hd.1
    intro j hj v a
    rcases h.twice_cover hj with ⟨i,c⟩|⟨i,k,c,rfl⟩
    · obtain ⟨p,ep,jp⟩ := (eu i j c).1
      exact d0 (eb jp (er ep)) (ef (em jp (el ep)) (((e _ _ c).1 _).mpr a))
    · obtain ⟨p,ep,jp⟩ := (eu i k c).2
      exact d1 (eb jp (er ep)) (eg (em jp (el ep)) (((e _ _ c).2 _).mpr a))
  exact td.symm ▸ hd.2

end IU872.ZF.Ops.Model

