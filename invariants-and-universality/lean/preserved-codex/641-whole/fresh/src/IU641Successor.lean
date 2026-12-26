import IU641Mix
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

open TailLift
namespace Trio
variable {F X Y : M.obj} {p q k l a b i j r d n : N M} {x y z : M.obj}


theorem nest {u v : M.obj} (hu : M.mem u (grid M)) (hv : M.mem v (grid M))
    (hx : M.mem x (grid M)) (h : a ≤ b) :
    splice M (splice M u v a) x b = splice M u (splice M v x b) a := by
  apply grid_ext (splice_grid (splice_grid hu hv a) hx b) (splice_grid hu (splice_grid hv hx b) a)
  intro r
  simp only [seq_read (splice_seq _ _ _ _)]
  rcases split_lt r a with l|l
  · rw [ite_eq_left l,ite_eq_left (tll l h),ite_eq_left l]
  · simp only [ite_eq_right (nlt l)]

theorem refine_head (p k u v e j : N M) (hk : K p < k) :
    ∃ q, K q = k ∧ L q = S j ∧
      ∀ x, M.mem x (grid M) → ∀ i, i < threeN M →
        front q x i = front p (splice M (point (if i = e then u else v)) x k) i := by
  let c (i : N M) := splice M (mask p i) (point (if i = e then u else v)) (K p)
  obtain ⟨m,t⟩ := encode3 (f:=c) (fun i => patch _ _ _)
  let q := index k (S j) 0 0 0 m
  have a : K q = k := lo_cp _ _
  refine ⟨q,a,by simp only [q,L,index,hi_cp,lo_cp],?_⟩
  intro x hx i hi
  have g : mask q i = c i := by simp only [q,index,mask,hi_cp,t i hi]
  rw [front,g,a]
  exact nest (point_mem _) (point_mem _) hx (le_of_lt hk)

/-- A single legal letter can be forced while preserving the entire
earlier finite record. The labels are fixed by the word, not chosen
by inspecting the new disagreement. -/
theorem successor (red : Reduction1 M F) (s : Sound F p) {e : N M} (he : e < threeN M) :
    ∃ q, Sound F q ∧ Next F e p q := by
  obtain ⟨k,j,u,v,z,a,hk,hj,hz,g⟩ := fork red p
  obtain ⟨t,tk,tl,b⟩ := refine_head p k u v e j hk
  let A (w) := splice M (point u) w k
  let B (w) := splice M (point v) w k
  have mix (w) (hw : M.mem w (grid M)) : Mixed F p e (A w) (B w) (out F t w) := by
    intro i hi
    rw [out_eq,b w hw i hi,out_eq,out_eq]
    split <;> rfl
  obtain ⟨q,qk,ql,qd,good,close,eq,sm⟩ := tighten red hz t a (depth p) (by
    intro w hw cw i hi
    rw [tl]
    exact (mix w hw).tail s (g w hw cw) hj hi)
  have mq : Mixed F p e (A (hub q)) (B (hub q)) (sample F q) := by
    rw [sm]
    exact mix _ (hub_mem q).1
  have f := g _ (hub_mem q).1 close
  have lj := ql.trans tl
  have a' : Settled (sample F q) (S j) (depth q) := lj ▸ (good _ (hub_mem q)).2.1
  obtain ⟨d,l,h,r⟩ := mq.new s f hj he red a'
  refine ⟨q,good,(qk.trans tk).symm ▸ hk,lj.symm ▸ ltS.mpr hj,qd,?_,
    fun _ _ _ hd => mq.old s f hj hd,⟨j,d,hj,l,h,r⟩,
    fun _ _ _ b' _ r' => mq.label s f b' r'⟩
  intro i hi w hw
  rw [eq,b _ (hub_mem q).1 _ hi]
  simp only [front,seq_read (splice_seq _ _ _ _),ite_eq_left hw]

theorem initial (M : Model.{u}) (F : M.obj) :
    ∃ p, Sound F p := by
  let p := index (M:=M) 0 0 0 0 0 0
  have a : K p = 0 := lo_cp _ _
  have b : L p = 0 := by simp only [p,index,L,hi_cp,lo_cp]
  refine ⟨p,?_⟩
  intro x hx
  rw [b]
  refine ⟨?_,fun r hr => (lt0 _ hr).elim,fun _ _ r hr => (lt0 _ hr).elim⟩
  intro i _
  rw [out_eq,front,a,mask,splice0 (point_mem _) hx.1]
  exact fun _ _ => rfl

end Trio
end IU641.FO
