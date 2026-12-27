import CrossNext
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P L T D Q R a p q x y b t u : M.obj} {G : Set M.obj}

namespace Stage
variable (s : Stage M P L T D Q R a) (g : Generic (internalOrder s.it.orderOn) G)
    (A : Stock (s.world g)) (tab : DyadicTables T D a s.site (s.before g) A)

include s g
theorem replace_prefix (hq : q ∈ segment M G R) (v : M.atPair q a t)
    (hp : M.mem p R) (pr : Prefix M p a x) (hx : x ∈ segment M G Q)
    (u : M.atPair p a t) : p ∈ segment M G R := by
  have up : x ∈ segment M G R :=
    ⟨hx.1,cut_inside s.left s.right (fun _ h => (M.mem_succ _ _).mpr (.inl h)) _ hx.2⟩
  obtain ⟨r,hr,rq,rx⟩ := (s.after_meets g).directed _ _ hq up
  obtain ⟨y,k⟩ := prefix_exists M r a
  have r₀ := ((s.right _).mp hr.2).1
  have f := (s.it.projections.restrict _ s.here _ _ r₀ k).2.2.1 x
    ((s.left _).mp hx.2).1 ((s.left _).mp hx.2).2 rx
  obtain ⟨w,hw,l⟩ := ((s.it.order _ _ r₀ ((s.right _).mp hq.2).1).mp rq) _ _ v
  have h := (s.right _).mp hp
  apply (s.after_meets g).weak _ _ hr hp
  apply append_below s.it s.here h.1 h.2 r₀ pr k f
  intro z hz
  have eq := ((s.it.conditions _).mp h.1).1.2.1 _ _ _ u hz
  subst z
  refine ⟨w,hw,l.imp id ?_⟩
  rintro ⟨i,hi,r⟩
  exact equal_prefix hi k ▸ r

include tab in
theorem successor_test (hp : M.mem p R) (pr : Prefix M p a x) :
    p ∈ segment M G R ↔ x ∈ segment M G Q ∧
      ∀ v, M.atPair p a v → (s.before g).name v ∈ s.active g A := by
  refine ⟨fun h => s.successor_forward g A tab h pr,?_⟩
  rintro ⟨hx,test⟩
  have m := (s.right _).mp hp
  by_cases z : ∃ t, M.atPair p a t
  · obtain ⟨u,hu⟩ := z
    obtain ⟨q,hq,v,hv,d⟩ := test _ hu
    obtain ⟨l,_,k,rfl,t⟩ := ((s.it.conditions _).mp m.1).2 _ _ hu
    have pu : permitted M T a (segment M G Q) u := ⟨l,equal_prefix pr k ▸ hx,t⟩
    have pv := s.slot g hq hv
    have b := (tab.compares _ _ pv pu).mp d.2.2
    obtain ⟨w,hw,wx,r⟩ := s.insert_at g hx pv
    obtain ⟨y,hy,yw,j⟩ := s.extend_at g b hw
    have yy := (s.left _).mp hy.2
    obtain ⟨p',ok,e,k',b'⟩ := append_value s.it s.here yy.1 yy.2
      (strengthen_t s.it s.here s.left hw.2 hy.2 yw r)
    have p'G := s.replace_prefix g hq hv ((s.right _).mpr ⟨ok,e⟩) k' hy b'
    have yx := (cut_order s.it.orderOn s.left).transitive _ _ _ hy.2 hw.2 hx.2 yw wx
    apply (s.after_meets g).weak _ _ p'G hp
    apply append_below s.it s.here m.1 m.2 ok pr k' yx
    intro i hi
    have eq := ((s.it.conditions _).mp m.1).1.2.1 _ _ _ hu hi
    exact ⟨_,b',eq ▸ j⟩
  · have eq : p = x := by
      apply M.laws.ext
      intro i
      refine ⟨?_,fun k => ((pr i).mp k).1⟩
      intro h
      obtain ⟨u,t,rfl⟩ := ((s.it.conditions _).mp m.1).1.1 _ h
      exact (pr _).mpr ⟨h,u,t,rfl,((M.mem_succ _ _).mp (m.2 _ ⟨t,h⟩)).resolve_right
        (fun f => z ⟨t,f ▸ h⟩)⟩
    exact ⟨eq.symm ▸ hx.1,hp⟩

end Stage

end IU13B2.Dyadic.Cross
