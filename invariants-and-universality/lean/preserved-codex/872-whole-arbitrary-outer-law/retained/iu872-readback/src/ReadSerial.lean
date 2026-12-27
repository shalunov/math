import ReadRoster

namespace IU872.ZF
universe u
variable {V : Type u}
set_option maxHeartbeats 6000000
noncomputable section
namespace Ops.Model.ArrayData
variable {M : Ops V} {h : M.Model} {D q I a L G K F r x v t u w n m i j c k l b W Y Z B P H U C : V}
variable (A : h.ArrayData D q I a)
local notation "X" => M.El (h.space I D)

def Serial (x B : V) :=
  (∀ n m r, M.E n M.N → M.E m M.N → M.E r h.tape → A.Low n r x →
    ∃ c, M.E c M.N ∧ M.App B c (M.op n (M.op m r))) ∧
  (∀ c n m r, M.App B c (M.op n (M.op m r)) →
    M.E c M.N ∧ M.E n M.N ∧ M.E m M.N ∧ M.E r h.tape ∧ A.Low n r x) ∧
  ∀ c n m r i j t, M.App B c (M.op n (M.op m r)) → M.App B c (M.op i (M.op j t)) →
    n = i ∧ m = j ∧ Band h I n m r t

theorem serialize (ro : A.Roster x Z) : ∃ B, A.Serial x B := by
  obtain ⟨Y,ey⟩ := h.node_table
  let p := fun c s => ∃ n m r a b j y, s = M.op n (M.op m r) ∧ A.Low n r x ∧
    M.Enc h.pairTable j a c ∧ M.Enc h.pairTable m b a ∧ M.App Y j (M.op n y) ∧
    h.Label m r b ∧ ∀ i, M.E i n → M.E i I → ∃ k u, M.App y i k ∧
      M.App Z (M.op i k) u ∧ RowBits h r i u
  obtain ⟨B,_,eb⟩ := h.graph M.N (h.prod M.N (h.prod M.N h.tape)) p
    (by unfold p Low CoinDraw Read Same Label DigitsRel RowBits Enc; zf_form)
  have typed {c n m r} (e : M.App B c (M.op n (M.op m r))) :
      M.E c M.N ∧ M.E n M.N ∧ M.E m M.N ∧ M.E r h.tape ∧ A.Low n r x := by
    obtain ⟨hc,hs,n',m',r',_,_,_,_,eq,low,_⟩ := (eb _ _).mp e
    obtain ⟨rfl,eq'⟩ := h.op_inj.mp eq
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq'
    obtain ⟨_,_,hn,hp,eq⟩ := h.prod_iff.mp hs
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
    obtain ⟨_,_,hm,hr,eq⟩ := h.prod_iff.mp hp
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
    exact ⟨hc,hn,hm,hr,low⟩
  refine ⟨B,?_,fun _ _ _ _ e => typed e,?_⟩
  · intro n m r hn hm hr low
    let q := fun i k => M.E i n → M.E i I → ∃ u, M.App Z (M.op i k) u ∧ RowBits h r i u
    obtain ⟨y,fy,good⟩ := h.least_map M.N q (by unfold q RowBits Enc; zf_form) (by
      intro i _
      by_cases a : M.E i n ∧ M.E i I
      · obtain ⟨j,u,hj,zj,d⟩ := ro.2 _ _ low i a.1 a.2
        exact ⟨j,hj,fun _ _ => ⟨_,zj,d⟩⟩
      exact ⟨_,h.ind.1,fun f g => (a ⟨f,g⟩).elim⟩)
    obtain ⟨j,hj,d⟩ := h.node_exists hn (h.space_iff.mpr fy)
    obtain ⟨b,hb,lb⟩ := h.label_exists hm hr
    obtain ⟨a,ha,ma,_⟩ := h.pair_table_total hm hb
    obtain ⟨c,hc,jc,_⟩ := h.pair_table_total hj ha
    refine ⟨c,hc,(eb _ _).mpr ⟨hc,h.prod_iff.mpr ⟨n,_,hn,h.prod_iff.mpr ⟨m,r,hm,hr,rfl⟩,rfl⟩,
      n,m,r,a,b,j,y,rfl,low,jc,ma,(ey _ _ _).mpr d,lb,?_⟩⟩
    intro i hi ii
    obtain ⟨k,_,ik,_⟩ := fy.2 _ (A.subset _ ii)
    obtain ⟨u,e⟩ := (good _ _ ik).1 hi ii
    exact ⟨k,u,ik,e⟩
  intro c n m r i j t cr ct
  have hr := (typed cr).2.2.2.1
  have ht := (typed ct).2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,eq,_,a,b,d,l,s⟩ := (eb _ _).mp cr
  obtain ⟨rfl,e⟩ := h.op_inj.mp eq
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
  obtain ⟨_,_,_,_,_,_,_,_,_,eq,_,a',b',d',l',s'⟩ := (eb _ _).mp ct
  obtain ⟨rfl,e⟩ := h.op_inj.mp eq
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
  obtain ⟨rfl,rfl⟩ := h.enc_inj a a'
  obtain ⟨rfl,rfl⟩ := h.enc_inj b b'
  obtain ⟨rfl,same⟩ := h.node_unique ((ey _ _ _).mp d) ((ey _ _ _).mp d')
  refine ⟨rfl,rfl,h.label_same hr ht l l',?_⟩
  intro i hi ii j k e v
  obtain ⟨w,u,iw,wu,ru⟩ := s i hi ii
  obtain ⟨w',u',iw',wu',tu⟩ := s' i hi ii
  obtain rfl := h.app_unique (h.space_iff.mp ((ey _ _ _).mp d').2.1) ((same i hi w).mp iw) iw'
  obtain rfl := ro.1 _ _ _ _ wu wu'
  exact (ru j k e v).symm.trans (tu j k e v)

end Ops.Model.ArrayData
namespace ZFAD
variable {E : V → V → Prop} (z : ZFAD E)
variable {D q I a L G K F J b i x v t : V}
local notation "X" => z.ops.El (z.model.space I D)

end ZFAD
end
end IU872.ZF

