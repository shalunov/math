import CopyTopology1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

variable {H : GroupCode M} {s f : M.obj}

theorem move_sections (a : GroupTopology G t) (j : Copy G H f) (c : CopiedTopology G H t s f)
    (R : M.obj) : ∃ Q, ∀ x U, M.mem x G.carrier → M.mem U t →
      Refines M t R k x U → ∀ V, (∀ y, M.mem y U → M.mem (M.app f y) V) →
        Refines M s Q k (M.app f x) V := by
  obtain ⟨P,p⟩ := M.cartesian H.carrier k
  obtain ⟨Q,q⟩ := M.cut P (push f (M.env R))
    (fun v => ∃ x y i, v 0 = M.ordered y i ∧ M.atPair (v 1) x y ∧ M.atPair (v 2) x i)
    (by sets16410)
  refine ⟨Q,fun x U hx _ b V sub => ?_⟩
  obtain ⟨i,W,hi,hw,xw,wu,code⟩ := b
  obtain ⟨A,ha,h,out⟩ := open_image G a j c hw
  refine ⟨i,A,hi,ha,(h _ hx).mpr xw,?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := out _ hz
    exact sub y (wu _ hy)
  · intro z
    constructor
    · intro hz
      obtain ⟨y,hy,rfl⟩ := out _ hz
      have e := j.map.2 _ (a.subsets _ hw _ hy)
      exact (q _).mpr ⟨(p _).mpr ⟨_,_,e.1,hi,rfl⟩,y,_,_,rfl,e.2,(code _).mp hy⟩
    · intro hit
      obtain ⟨_,y,v,l,e,b,r⟩ := (q _).mp hit
      change M.ordered z i = M.ordered v l at e
      obtain ⟨rfl,rfl⟩ := ordered_inj e
      exact map_at j.map b ▸ (h _ (pair_domain j.map b).1).mpr ((code _).mpr r)

theorem copy_metric (a : Metrizable G t) (w : WeightLE G t k) (j : Copy G H f)
    (c : CopiedTopology G H t s f) : Metrizable H s ∧ WeightLE H s k ∧ TopEmbedding G H t s f := by
  obtain ⟨top,emb⟩ := copy_topology G a.toGroupTopology j c
  refine ⟨⟨top,?_,?_⟩,?_,emb⟩
  · intro u v hu hv ne
    obtain ⟨x,hx,rfl⟩ := j.onto _ hu
    obtain ⟨y,hy,rfl⟩ := j.onto _ hv
    obtain ⟨A,B,ha,hb,xa,yb,dis⟩ := a.hausdorff x y hx hy (fun e => ne (congrArg (M.app f) e))
    obtain ⟨U,u,r,out⟩ := open_image G a.toGroupTopology j c ha
    obtain ⟨V,v,z,_⟩ := open_image G a.toGroupTopology j c hb
    refine ⟨U,V,u,v,(r _ hx).mpr xa,(z _ hy).mpr yb,?_⟩
    intro b bu bv
    obtain ⟨d,da,rfl⟩ := out _ bu
    exact dis _ da ((z _ (a.subsets _ ha _ da)).mp bv)
  · obtain ⟨R,b⟩ := a.atUnit
    obtain ⟨Q,h⟩ := move_sections G (k := M.omega) a.toGroupTopology j c R
    refine ⟨Q,fun V hv eV => ?_⟩
    rw [← j.unit] at eV ⊢
    obtain ⟨U,hu,eu,sub⟩ := emb.2.1 V hv _ G.unit_mem eV
    exact h _ _ G.unit_mem hu (b _ hu eu) V sub
  · obtain ⟨R,b⟩ := w
    obtain ⟨Q,h⟩ := move_sections G (k := k) a.toGroupTopology j c R
    refine ⟨Q,fun V hv z hz zv => ?_⟩
    obtain ⟨x,hx,rfl⟩ := j.onto _ hz
    obtain ⟨U,hu,xu,sub⟩ := emb.2.1 V hv _ hx zv
    exact h _ _ hx hu (b _ hu _ hx xu) V sub

theorem small_copy (size : M.AtMost G.carrier k) (a : Metrizable G t) (w : WeightLE G t k) :
    ∃ H : GroupCode M, ∃ s f, M.sub H.carrier k ∧ Copy G H f ∧
      Metrizable H s ∧ WeightLE H s k ∧ TopEmbedding G H t s f := by
  obtain ⟨H,f,sub,j⟩ := ordinal_copy G size
  obtain ⟨s,c⟩ := copy_space G H t f
  exact ⟨H,s,f,sub,j,copy_metric G a w j c⟩

end IU1796.Ground
