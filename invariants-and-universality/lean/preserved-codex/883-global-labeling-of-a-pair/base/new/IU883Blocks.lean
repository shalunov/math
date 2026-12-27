import IU883Chart
open IU16410 IU823FO IU622F IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU883
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

/- Two common extensions are chosen at each cut, independent of all the
earlier bits. Each later disagreement then meets more of the dense tests,
even if we substitute arbitrary binary prefixes before that cut. -/

theorem span_put {p u : N M} (h : lo p < lo u) : lo (put p u) = lo u := by
  rw [size_put,stop,ite_eq_left h]

theorem put_ext {p u v : N M} (h : lo p < lo u) (e : Pre u v) :
    Pre (put p u) (put p v) := by
  have l : lo (put p u) ≤ lo (put p v) := by
    rw [span_put h,span_put (tll h e.1)]; exact e.1
  refine ⟨l,fun i k => ?_⟩
  rw [look_put k, look_put (tll k l), e.2 i (by rwa [span_put h] at k)]

theorem back {p u v : N M} (h : lo p < lo u) (e : Pre (put p u) v) :
    Pre v (put p (put u v)) := by
  have k := e.1
  rw [span_put h] at k
  have l : lo v ≤ lo (put p (put u v)) := by
    rw [span_put (trans h (grow _ _)),size_put,stop]
    split
    · exact refl _
    · rw [anti k ((total _ _).resolve_right (by assumption))]
      exact .inr (next _)
  refine ⟨l,fun i t => ?_⟩
  rw [look_put (tll t l)]
  rcases split_lt i (lo u) with f|f
  · have b : i < lo (put p u) := by rwa [span_put h]
    rw [← e.2 i b,look_put b,look_put (trans f (grow _ _)),ite_eq_left f]
  · have g := tll t l
    rw [span_put (trans h (grow _ _))] at g
    rw [ite_eq_right (nlt (ll (.inr h) f)),look_put g,ite_eq_right (nlt f)]

def Box (a : Real M) (j p q u v : N M) :=
  ∃ w, Signal a j w ∧ Pre (look w 0) (put p u) ∧ Pre (look w 1) (put q v)

theorem box_extend {a : Real M} {j p q u v u' v' : N M} (x : lo p < lo u) (y : lo q < lo v)
    (r : Pre u u') (s : Pre v v') (b : Box a j p q u v) : Box a j p q u' v' := by
  obtain ⟨w,h,i,k⟩ := b
  exact ⟨w,h,i.trans (put_ext x r),k.trans (put_ext y s)⟩

theorem box_one {a : Real M} (d : DenseAt 1 a) (j p q u v : N M)
    (x : lo p < lo u) (y : lo q < lo v) :
    ∃ u' v', Pre u u' ∧ Pre v v' ∧ Box a j p q u' v' := by
  let m := tab 1 (fun _ => put p u)
  have b : look m 0 = put p u := look_tab (a:=fun _ => put p u)
    (graph_exists (Num.const _)) (next _)
  obtain ⟨w,r,k⟩ := d j (bundle 1 m (put q v))
  have l := k 0 (ltS.mpr (zle _))
  have t := k 1 (next _)
  rw [bundle_left (m:=1) _ _ (next 0),b] at l
  rw [bundle_right] at t
  exact ⟨_,_,prePut _ _,prePut _ _,w,r,back x l,back y t⟩

def Twin (a : Real M) (t u v : N M) :=
  Box a (lo t) (lo (hi t)) (hi (hi t)) u v ∧
  Box a (lo t) (hi (hi t)) (lo (hi t)) v u

def Req (a : Real M) (n t u v : N M) :=
  lo (lo (hi t)) = n → lo (hi (hi t)) = n → Twin a t u v

theorem req_ext {a : Real M} {n t u v u' v' : N M} (x : n < lo u) (y : n < lo v)
    (r : Pre u u') (s : Pre v v') (b : Req a n t u v) : Req a n t u' v' := by
  intro l k
  obtain ⟨p,q⟩ := b l k
  exact ⟨box_extend (l.symm ▸ x) (k.symm ▸ y) r s p,
    box_extend (k.symm ▸ y) (l.symm ▸ x) s r q⟩

theorem req_one {a : Real M} (d : DenseAt 1 a) {n u v : N M} (x : n < lo u)
    (y : n < lo v) (t : N M) : ∃ u' v', Pre u u' ∧ Pre v v' ∧ Req a n t u' v' := by
  by_cases h : lo (lo (hi t)) = n ∧ lo (hi (hi t)) = n
  · have l : lo (lo (hi t)) < lo u := by rwa [h.1]
    have k : lo (hi (hi t)) < lo v := by rwa [h.2]
    obtain ⟨U,V,r,s,b⟩ := box_one d (lo t) _ _ _ _ l k
    obtain ⟨V',U',s',r',c⟩ := box_one d (lo t) _ _ _ _ (tll k s.1) (tll l r.1)
    exact ⟨_,_,r.trans r',s.trans s',fun _ _ => ⟨box_extend (tll l r.1) (tll k s.1) r' s' b,c⟩⟩
  · exact ⟨u,v,Pre.refl _,Pre.refl _,fun i j => (h ⟨i,j⟩).elim⟩

def Start (n u v : N M) := n < lo u ∧ n < lo v ∧ look u n = 0 ∧ look v n = 1

theorem many {a : Real M} (d : DenseAt 1 a) (n b : N M) :
    ∃ u v, Start n u v ∧ ∀ t, t < b → Req a n t u v := by
  apply D.ind (r:=fun b => ∃ u v, Start n u v ∧ ∀ t, t < b → Req a n t u v) _ _ _ b
  · unfold Start Req Twin Box Signal; fpure
  · let z := tab (S n) (fun _ => 0)
    let o := tab (S n) (fun _ => 1)
    refine ⟨z,o,⟨?_,?_,?_,?_⟩,fun t h => (lt0 t h).elim⟩
    · unfold z; rw [lo_tab]; exact next _
    · unfold o; rw [lo_tab]; exact next _
    · exact look_tab (a:=fun _ => 0) (graph_exists (Num.const _)) (next _)
    · exact look_tab (a:=fun _ => 1) (graph_exists (Num.const _)) (next _)
  · rintro k ⟨u,v,⟨x,y,i,j⟩,e⟩
    obtain ⟨u',v',r,s,g⟩ := req_one d x y k
    refine ⟨_,_,⟨tll x r.1,tll y s.1,(r.2 _ x).symm.trans i,(s.2 _ y).symm.trans j⟩,?_⟩
    intro t h
    rcases ltS.mp h with rfl|l
    · exact g
    · exact req_ext x y r s (e _ l)


def bound (n : N M) := S (cp n (cp (roof n 1) (roof n 1)))
def Ready (a : Real M) (n b : N M) :=
  Start n (lo b) (hi b) ∧ lo (lo b) = lo (hi b) ∧
    ∀ t, t < bound n → Req a n t (lo b) (hi b)
def block (a : Real M) (n : N M) := IU622F.least (Ready a n)

theorem dReady (a : Real M) (x : Num A i) (y : Num A j) :
    D A (fun z => Ready a (i z) (j z)) := by
  unfold Ready Start bound roof Req Twin Box Signal
  repeat' first | with_reducible apply cap_num | fo7
  all_goals assumption

theorem numBlock (a : Real M) (x : Num A i) : Num A (fun z => block a (i z)) := by
  apply numLeast (p:=fun z => Ready a (i z))
  exact dReady a x.up (Num.norm (V.last _))

theorem ready {a : Real M} (d : DenseAt 1 a) (n : N M) : Ready a n (block a n) := by
  apply (least_spec (P:=Ready a n) (dReady a (Num.const _) (Num.norm (V.root M))) _).1
  obtain ⟨u,v,⟨x,y,i,j⟩,e⟩ := many d n (bound n)
  let w := cp (S (plus (lo u) (lo v))) (0 : N M)
  have k : lo u < lo w := by unfold w; rw [lo_cp]; exact ltS.mpr (leP _ _)
  have l : lo v < lo w := by unfold w; rw [lo_cp]; exact ltS.mpr (leQ _ _)
  have r := prePut u w
  have s := prePut v w
  refine ⟨cp (put u w) (put v w),?_⟩
  unfold Ready
  rw [lo_cp,hi_cp]
  exact ⟨⟨tll x r.1,tll y s.1,(r.2 _ x).symm.trans i,(s.2 _ y).symm.trans j⟩,
    (span_put k).trans (span_put l).symm,fun t h => req_ext x y r s (e t h)⟩

def headWord (x : Real M) (n : N M) := tab n (bit x)
theorem prefix_len (x : Real M) (n : N M) : lo (headWord x n) = n := lo_tab _ _
theorem prefix_read (x : Real M) {n i : N M} (h : i < n) :
    look (headWord x n) i = bit x i := look_tab (bitIn x) h
theorem prefix_bound (x : Real M) (n : N M) : headWord x n ≤ roof n 1 := by
  apply tab_bound (bitIn x) (refl n)
  intro i _
  unfold bit; split
  · exact refl _
  · exact zle _

theorem meets {a : Real M} (d : DenseAt 1 a) {n j : N M} (h : j ≤ n)
    (x y : Real M) : Twin a (cp j (cp (headWord x n) (headWord y n))) (lo (block a n)) (hi (block a n)) := by
  apply (ready d n).2.2 _ (ltS.mpr (cp_mono h (cp_mono (prefix_bound _ _) (prefix_bound _ _))))
  · rw [hi_cp,lo_cp,prefix_len]
  · rw [hi_cp,hi_cp,prefix_len]

end IU883
