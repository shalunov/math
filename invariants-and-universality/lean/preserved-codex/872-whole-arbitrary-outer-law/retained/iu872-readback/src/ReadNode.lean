import ReadSpill

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {R : V}

def Node (j n y : V) := M.E n M.N ∧ M.E y h.reals ∧
  ∃ p c, M.Pref n y p ∧ M.Enc h.pairTable n c j ∧ h.Hist p p n c

theorem node_exists (hn : M.E n M.N) (hy : M.E y h.reals) :
    ∃ j, M.E j M.N ∧ h.Node j n y := by
  obtain ⟨p,pp,fp⟩ := h.pref_exists hn hy
  obtain ⟨c,hc,e⟩ := h.hist_exists hn fp fp
  exact ⟨_,(h.bp ⟨n,hn⟩ ⟨c,hc⟩).property,hn,hy,p,c,pp,h.benc ⟨n,hn⟩ ⟨c,hc⟩,e⟩

theorem node_change (d : h.Node j n y) (hz : M.E z h.reals) (s : M.Same n y z) :
    h.Node j n z := by
  obtain ⟨hn,_,p,c,pp,a,b⟩ := d
  exact ⟨hn,hz,p,c,pref_transfer s pp,a,b⟩

theorem node_unique (d : h.Node j n y) (e : h.Node j m z) :
    n = m ∧ M.Same n y z := by
  obtain ⟨hn,hy,p,c,pp,a,b⟩ := d
  obtain ⟨_,hz,q,c',pq,a',b'⟩ := e
  obtain ⟨rfl,rfl⟩ := h.enc_inj a a'
  have fp := h.pref_fun hn hy pp
  have fq := h.pref_fun hn hz pq
  have hj := ((h.pairTable_spec _ _ _).mp a).2.2.1
  let l := h.bp ⟨j,hj⟩ ⟨_,h.ind.1⟩
  have idx : h.PosIndex false l.val (M.op p p) :=
    ⟨j,M.zero,n,c,p,p,h.benc ⟨_,hj⟩ ⟨_,h.ind.1⟩,a,fp,fp,rfl,b⟩
  have idx' : h.PosIndex false l.val (M.op q q) :=
    ⟨j,M.zero,n,c,q,q,h.benc ⟨_,hj⟩ ⟨_,h.ind.1⟩,a,fq,fq,rfl,b'⟩
  obtain rfl := (h.op_inj.mp (h.posIndex_unique idx idx')).1
  refine ⟨rfl,?_⟩
  intro i hi v
  constructor
  · intro iv
    obtain ⟨a,w,_,aw,eq⟩ := (pq _).mp ((pp _).mpr ⟨i,v,hi,iv,rfl⟩)
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
    exact aw
  · intro iv
    obtain ⟨a,w,_,aw,eq⟩ := (pp _).mp ((pq _).mpr ⟨i,v,hi,iv,rfl⟩)
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
    exact aw

def Projected (R j x : V) :=
  ∃ n y t, h.Node j n y ∧ M.App R y (M.op x t)

def Follows (j k : V) := ∃ n y, h.Node j n y ∧ h.Node k (M.succ n) y

def CloseNode (R j x : V) :=
  ∃ n y r t, h.Node j n y ∧ M.App R y (M.op r t) ∧ M.Same n x r

theorem projected_table (rd : h.Reading A G R) :
    ∃ D, M.IsFun D M.N (M.pow h.tape) ∧
      ∀ j B, M.App D j B → ∀ x, M.E x B ↔ h.Projected R j x := by
  let p := fun j B => ∀ x, M.E x B ↔ h.Projected R j x
  have tot (j) (_ : M.E j M.N) : ∃ B, M.E B (M.pow h.tape) ∧ p j B ∧
      ∀ C, M.E C (M.pow h.tape) → p j C → C = B := by
    obtain ⟨B,eb⟩ := h.sep h.tape (h.Projected R j)
      (by unfold Projected Node Pref Hist Enc; zf_form)
    have pb : p j B := by
      intro x
      refine ⟨fun e => ((eb _).mp e).2,fun a => (eb _).mpr ⟨?_,a⟩⟩
      obtain ⟨_,_,_,_,v⟩ := a
      exact (rd.typed _ _ _ v).2.1
    exact ⟨B,h.pow.mpr (fun _ e => ((eb _).mp e).1),pb,
      fun _ _ e => h.ext fun _ => (e _).trans (pb _).symm⟩
  obtain ⟨D,fd,ed⟩ := h.function M.N (M.pow h.tape) p
    (by unfold p Projected Node Pref Hist Enc; zf_form) tot
  exact ⟨D,fd,fun _ _ e => ((ed _ _).mp e).2.2⟩

end
end IU872.ZF.Ops.Model

