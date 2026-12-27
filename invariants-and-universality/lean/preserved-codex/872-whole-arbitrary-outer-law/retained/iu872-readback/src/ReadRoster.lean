import ReadLaw

namespace IU872.ZF
universe u
variable {V : Type u}
set_option maxHeartbeats 6000000
noncomputable section
namespace Ops.Model.ArrayData
variable {M : Ops V} {h : M.Model} {D q I a L G K F r x v t u w n m i j c k l b W Y Z B P H U C : V}
variable (A : h.ArrayData D q I a)
local notation "X" => M.El (h.space I D)

def Low (n r x : V) := ∃ y, A.CoinDraw r y ∧ M.Same n x y

def RowBits (h : M.Model) (r i u : V) :=
  ∀ j k, M.Enc h.pairTable i j k → ∀ b, M.App u j b ↔ M.App r k b

def Band (h : M.Model) (I n m r t : V) :=
  M.Same m r t ∧ ∀ i, M.E i n → M.E i I → ∀ j k, M.Enc h.pairTable i j k →
    ∀ b, M.App r k b ↔ M.App t k b

theorem band_sym (e : Band h I n m r t) : Band h I n m t r :=
  ⟨same_flip e.1,fun _ a b _ _ d _ => (e.2 _ a b _ _ d _).symm⟩

theorem band_trans (e : Band h I n m r t) (f : Band h I n m t u) : Band h I n m r u :=
  ⟨same_join e.1 f.1,fun _ a b _ _ d _ => (e.2 _ a b _ _ d _).trans (f.2 _ a b _ _ d _)⟩

theorem band_refl : Band h I n m r r :=
  ⟨fun _ _ _ => Iff.rfl,fun _ _ _ _ _ _ _ => Iff.rfl⟩

def Roster (x Z : V) := (∀ i j u v, M.App Z (M.op i j) u → M.App Z (M.op i j) v → u = v) ∧
  ∀ n r, A.Low n r x → ∀ i, M.E i n → M.E i I →
    ∃ j u, M.E j M.N ∧ M.App Z (M.op i j) u ∧ RowBits h r i u

theorem roster_from_lists (d : h.Degrees D q L) (hx : M.E x (h.space I D))
    (fw : M.IsFun W I h.tape)
    (ew : ∀ i t v, M.App W i t → M.App x i v → h.ReadsClass v t) :
    ∃ Z, A.Roster x Z := by
  let p := fun key u => ∃ i j t w v b, key = M.op i j ∧ M.App W i t ∧
    M.IsFun w M.N h.tape ∧ h.Read M.N t w ∧ M.App w j v ∧ M.App a i b ∧ M.Flattens b u v
  obtain ⟨Z,_,ez⟩ := h.graph (h.prod I M.N) h.tape p (by
    unfold p Read Enc
    apply FO.ex; apply FO.ex; apply FO.ex; apply FO.ex; apply FO.ex; apply FO.ex
    apply FO.and; · zf_form
    apply FO.and; · zf_form
    apply FO.and; · zf_form
    apply FO.and; · zf_form
    apply FO.and; · zf_form
    apply FO.and; · zf_form
    apply FO.flattens <;> zf_form)
  refine ⟨Z,?_,?_⟩
  · intro i j u v e f
    obtain ⟨_,hu,i',j',t,w,s,b,eq,it,gw,r,js,_,flat⟩ := (ez _ _).mp e
    obtain ⟨_,hv,i'',j'',t',w',s',b',eq',it',gw',r',js',_,flat'⟩ := (ez _ _).mp f
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq'
    obtain rfl := h.app_unique fw it it'
    obtain rfl := h.read_unique (fun _ a => a) gw gw' r r'
    obtain rfl := h.app_unique gw js js'
    apply h.fun_ext (h.space_iff.mp hu) (h.space_iff.mp hv)
    intro l hl b lb
    obtain ⟨k,lk⟩ := h.twice_any hl
    exact ((flat' _ _ lk).2 b).mpr (((flat _ _ lk).2 b).mp lb)
  · rintro n r ⟨y,⟨z,hz,rz,zy⟩,same⟩ i hi ii
    obtain ⟨t,_,it,_⟩ := fw.2 _ ii
    obtain ⟨u,hu,iu,_⟩ := (h.space_iff.mp hz).2 _ ii
    obtain ⟨b,_,ib,_⟩ := A.param.2 _ ii
    obtain ⟨v,_,iv,_⟩ := (h.space_iff.mp hx).2 _ ii
    obtain ⟨w,gw,read,all⟩ := ew _ _ _ it iv
    obtain ⟨s,flat,sv⟩ := ((A.draw_iff _ _).mp zy).2.2 i ii b u v ib iu ((same i hi v).mp iv)
    have ss : M.E s v := ((d.classes _ _).mp sv).2 s |>.mpr
      ⟨(h.app_mem d.cover.1 sv).1,(d.kernel _ _ _ _ sv sv).mp rfl⟩
    obtain ⟨j,js⟩ := (all _).mp ss
    have hj := (h.app_mem gw js).1
    exact ⟨j,u,hj,(ez _ _).mpr ⟨h.prod_iff.mpr ⟨i,j,ii,hj,rfl⟩,hu,
      i,j,t,w,s,b,rfl,it,gw,read,js,ib,flat⟩,rz i ii u iu⟩

end Ops.Model.ArrayData
namespace ZFAD
variable {E : V → V → Prop} (z : ZFAD E)
variable {D q I a L G K F J b i x v t : V}
local notation "X" => z.ops.El (z.model.space I D)

theorem row_roster (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (x : X) : ∃ Z, A.Roster x.val Z := by
  let h := z.model
  obtain ⟨B,_,eb⟩ := h.graph I h.tape
    (fun i t => ∃ v, z.ops.App x.val i v ∧ h.ReadsClass v t)
    (by unfold Ops.Model.ReadsClass Ops.Model.Read Ops.IsFun Ops.Enc; zf_form)
  have fx := h.space_iff.mp x.property
  obtain ⟨W,fw,ew⟩ := z.choice (h.sub_count A.subset) B (by
    intro i hi
    obtain ⟨v,hv,iv,_⟩ := fx.2 _ hi
    obtain ⟨t,ht,e⟩ := h.lists_exist d hv
    exact ⟨t,ht,(eb _ _).mpr ⟨hi,ht,v,iv,e⟩⟩)
  apply A.roster_from_lists d x.property fw
  intro i t v it iv
  obtain ⟨_,_,u,iu,e⟩ := (eb _ _).mp (ew _ _ it)
  exact h.app_unique fx iu iv ▸ e

end ZFAD
end
end IU872.ZF

