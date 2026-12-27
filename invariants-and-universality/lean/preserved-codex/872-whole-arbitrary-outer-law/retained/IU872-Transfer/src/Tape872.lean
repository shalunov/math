import Shell872
import Proper872

/-! One internal binary tape codes an entire internal array. The
construction pairs actual indices, so sparse subarrays need no enumerator. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model) {I i j k l m n x f y z : V}

theorem enc_inj (e : M.Enc h.pairTable i j k) (d : M.Enc h.pairTable l m k) :
    i = l ∧ j = m := by
  obtain ⟨_,_,_,u⟩ := h.unpair_total ((h.pairTable_spec _ _ _).mp e).2.2.1
  exact ⟨(u _ _ e).1.trans (u _ _ d).1.symm,(u _ _ e).2.trans (u _ _ d).2.symm⟩

theorem enc_val (e : M.Enc h.pairTable i j k) (d : M.Enc h.pairTable i j n) : k = n := by
  obtain ⟨hi,hj,_⟩ := (h.pairTable_spec _ _ _).mp e
  obtain ⟨_,_,_,u⟩ := h.pair_table_total hi hj
  exact (u _ e).trans (u _ d).symm

def Read (I t z : V) :=
  ∀ i, M.E i I → ∀ x, M.App z i x →
    ∀ j k, M.Enc h.pairTable i j k → ∀ v, M.App x j v ↔ M.App t k v

theorem read_row (ft : M.E f h.tape) (hi : M.E i M.N) :
    ∃ x, M.E x h.tape ∧ ∀ j k, M.Enc h.pairTable i j k → ∀ v, M.App x j v ↔ M.App f k v := by
  let P := fun j v => ∃ k, M.Enc h.pairTable i j k ∧ M.App f k v
  have ff := h.space_iff.mp ft
  have tot : ∀ j, M.E j M.N → ∃ v, M.E v M.two ∧ P j v ∧ ∀ w, M.E w M.two → P j w → w = v := by
    intro j hj
    obtain ⟨k,hk,e,u⟩ := h.pair_table_total hi hj
    obtain ⟨v,hv,kv,d⟩ := ff.2 _ hk
    refine ⟨v,hv,⟨k,e,kv⟩,?_⟩
    rintro w _ ⟨l,el,lw⟩
    exact d w ((u _ el) ▸ lw)
  obtain ⟨x,hx,r⟩ := h.function M.N M.two P (by unfold P Enc; zf_form) tot
  refine ⟨x,h.space_iff.mpr hx,fun j k e v => ?_⟩
  rw [r]
  constructor
  · rintro ⟨_,_,l,el,lv⟩
    exact (h.enc_val el e) ▸ lv
  · exact fun kv => ⟨((h.pairTable_spec _ _ _).mp e).2.1,(h.app_mem ff kv).2,k,e,kv⟩

theorem read_unique (sub : M.Sub I M.N) (hz : M.IsFun z I h.tape) (hy : M.IsFun y I h.tape)
    (rz : h.Read I f z) (ry : h.Read I f y) : z = y := by
  apply h.fun_ext hz hy
  intro i hi x zx
  obtain ⟨u,hu,yu,_⟩ := hy.2 i hi
  have xu : x = u := by
    apply h.fun_ext (h.space_iff.mp (h.app_mem hz zx).2) (h.space_iff.mp hu)
    intro j hj v xv
    obtain ⟨k,_,e,_⟩ := h.pair_table_total (sub i hi) hj
    exact (ry i hi u yu _ _ e _).mpr ((rz i hi x zx _ _ e _).mp xv)
  exact xu.symm ▸ yu

theorem read_array (sub : M.Sub I M.N) (ft : M.E f h.tape) :
    ∃ z, M.IsFun z I h.tape ∧ h.Read I f z := by
  let P := fun i x => ∀ j k, M.Enc h.pairTable i j k → ∀ v, M.App x j v ↔ M.App f k v
  have tot : ∀ i, M.E i I → ∃ x, M.E x h.tape ∧ P i x ∧ ∀ y, M.E y h.tape → P i y → y = x := by
    intro i hi
    obtain ⟨x,hx,tx⟩ := h.read_row ft (sub i hi)
    refine ⟨x,hx,tx,fun y hy ty => h.fun_ext (h.space_iff.mp hy) (h.space_iff.mp hx) ?_⟩
    intro j hj v yv
    obtain ⟨k,_,e,_⟩ := h.pair_table_total (sub i hi) hj
    exact (tx _ _ e _).mpr ((ty _ _ e _).mp yv)
  obtain ⟨z,hz,r⟩ := h.function I h.tape P (by unfold P Enc; zf_form) tot
  exact ⟨z,hz,fun _ _ _ zx => ((r _ _).mp zx).2.2⟩

theorem write_array (hz : M.IsFun z I h.tape) :
    ∃ f, M.E f h.tape ∧ h.Read I f z := by
  let P := fun k v => ∃ i j, M.Enc h.pairTable i j k ∧
    ((M.E i I ∧ ∃ x, M.App z i x ∧ M.App x j v) ∨ (¬ M.E i I ∧ v = M.zero))
  have tot : ∀ k, M.E k M.N → ∃ v, M.E v M.two ∧ P k v ∧ ∀ w, M.E w M.two → P k w → w = v := by
    intro k hk
    obtain ⟨i,j,e,u⟩ := h.unpair_total hk
    have hj := ((h.pairTable_spec _ _ _).mp e).2.1
    by_cases hi : M.E i I
    · obtain ⟨x,hx,zx,ux⟩ := hz.2 i hi
      obtain ⟨v,hv,xv,uv⟩ := (h.space_iff.mp hx).2 _ hj
      refine ⟨v,hv,⟨i,j,e,.inl ⟨hi,x,zx,xv⟩⟩,?_⟩
      rintro w _ ⟨a,b,r,vw⟩
      obtain ⟨rfl,rfl⟩ := u _ _ r
      obtain ⟨y,zy,yv⟩ := (vw.resolve_right (fun p => p.1 hi)).2
      exact uv w ((ux y zy) ▸ yv)
    · refine ⟨_,h.zero_bit,⟨i,j,e,.inr ⟨hi,rfl⟩⟩,?_⟩
      rintro w _ ⟨a,b,r,vw⟩
      obtain ⟨rfl,rfl⟩ := u _ _ r
      exact (vw.resolve_left (fun p => hi p.1)).2
  obtain ⟨f,hf,r⟩ := h.function M.N M.two P (by unfold P Enc; zf_form) tot
  refine ⟨f,h.space_iff.mpr hf,fun i hi x zx j k e v => ?_⟩
  rw [r]
  constructor
  · intro xv
    exact ⟨((h.pairTable_spec _ _ _).mp e).2.2.1,
      (h.app_mem (h.space_iff.mp (h.app_mem hz zx).2) xv).2, i,j,e,.inl ⟨hi,x,zx,xv⟩⟩
  · rintro ⟨_,_,a,b,ab,t⟩
    obtain ⟨rfl,rfl⟩ := h.enc_inj ab e
    obtain ⟨y,zy,yv⟩ := (t.resolve_right (fun d => d.1 hi)).2
    exact h.app_unique hz zy zx ▸ yv

theorem tape_cover (sub : M.Sub I M.N) :
    ∃ r, M.Cover r h.tape (h.space I h.tape) ∧ ∀ f z,
      M.App r f z ↔ M.E f h.tape ∧ M.IsFun z I h.tape ∧ h.Read I f z := by
  have tot : ∀ f, M.E f h.tape →
      ∃ z, M.E z (h.space I h.tape) ∧ h.Read I f z ∧
        ∀ y, M.E y (h.space I h.tape) → h.Read I f y → y = z := by
    intro f hf
    obtain ⟨z,hz,u⟩ := h.read_array sub hf
    exact ⟨z,h.space_iff.mpr hz,u,fun y hy v => h.read_unique sub (h.space_iff.mp hy) hz v u⟩
  obtain ⟨r,hr,tr⟩ := h.function _ _ (h.Read I) (by unfold Read Enc; zf_form) tot
  refine ⟨r,⟨hr,?_⟩,fun f z => (tr _ _).trans (and_congr Iff.rfl (and_congr h.space_iff Iff.rfl))⟩
  intro z hz
  obtain ⟨f,hf,u⟩ := h.write_array (h.space_iff.mp hz)
  exact ⟨f,hf,(tr _ _).mpr ⟨hf,hz,u⟩⟩

theorem one_tape (ad : h.AD) {D q : V} (d : h.Degrees D q n) (sub : M.Sub I M.N) :
    ∃ r, M.Cover r h.tape (h.space I D) ∧ ∀ f e,
      M.App r f e ↔ M.E f h.tape ∧ M.IsFun e I D ∧
        ∃ z, M.IsFun z I h.tape ∧ h.Read I f z ∧ M.Lifts I q z e := by
  obtain ⟨s,cs,es⟩ := h.tape_cover sub
  obtain ⟨t,ct,et⟩ := h.array_cover ad (h.sub_count sub) d.cover
  let P := fun f e => ∃ z, M.App s f z ∧ M.App t z e
  have tot : ∀ f, M.E f h.tape → ∃ e, M.E e (h.space I D) ∧ P f e ∧
      ∀ w, M.E w (h.space I D) → P f w → w = e := by
    intro f hf
    obtain ⟨z,hz,sz,uz⟩ := cs.1.2 _ hf
    obtain ⟨e,he,te,ue⟩ := ct.1.2 _ hz
    refine ⟨e,he,⟨z,sz,te⟩,?_⟩
    rintro w _ ⟨x,sx,tx⟩
    exact ue w ((uz x sx) ▸ tx)
  obtain ⟨r,hr,rp⟩ := h.function _ _ P (by unfold P; zf_form) tot
  refine ⟨r,⟨hr,?_⟩,?_⟩
  · intro e he
    obtain ⟨z,hz,te⟩ := ct.2 _ he
    obtain ⟨f,hf,sz⟩ := cs.2 _ hz
    exact ⟨f,hf,(rp _ _).mpr ⟨hf,he,z,sz,te⟩⟩
  · intro f e
    rw [rp,h.space_iff]
    constructor
    · rintro ⟨hf,he,z,sz,te⟩
      exact ⟨hf,he,z,((es _ _).mp sz).2.1,((es _ _).mp sz).2.2,((et _ _).mp te).2.2⟩
    · rintro ⟨hf,he,z,hz,rz,l⟩
      exact ⟨hf,he,z,(es _ _).mpr ⟨hf,hz,rz⟩,(et _ _).mpr ⟨hz,he,l⟩⟩
end IU872.ZF.Ops.Model
