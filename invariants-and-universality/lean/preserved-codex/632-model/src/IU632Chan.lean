import IU632Davis
import IU632WellOrder
import IU632Parts

/-! Countability of well-orderable families of E₀ classes. -/
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

theorem class_of_member {q : M.obj} {x : Real M} (h : M.mem q (quot M))
    (e : M.mem x.v q) : q = cls x := by
  obtain ⟨y,rfl⟩ := (mem_quot _ _).mp h
  obtain ⟨_,n,hn,k⟩ := (mem_cls _ _).mp e
  exact (cls_eq _ _).mpr ⟨⟨n,hn⟩,fun j hj => (bits_iff _ _ _).mpr (k _ j.ok (nlt hj))⟩

theorem chan_countable (ad : AD M) {A κ : M.obj} (hk : M.Ordinal κ)
    (hA : sub M.mem A (quot M)) (h : Embeds M A κ) :
    Embeds M (M.sUnion A) M.omega ∧ Embeds M A M.omega := by
  obtain ⟨g,hg,inj⟩ := h
  have subU : sub M.mem (M.sUnion A) (cantor M) := by
    intro r hr
    obtain ⟨q,hq,k⟩ := (M.union_spec _ _).mp hr
    obtain ⟨x,rfl⟩ := (mem_quot _ _).mp (hA _ hq)
    exact ((mem_cls _ _).mp k).1
  have clsA (x : Real M) (hx : M.mem x.v (M.sUnion A)) : M.mem (cls x) A := by
    obtain ⟨q,hq,k⟩ := (M.union_spec _ _).mp hx
    exact class_of_member (hA q hq) k ▸ hq

  have types (x : Real M) (hx : M.mem x.v (M.sUnion A)) : M.mem (read M g (cls x)) κ := by
    obtain ⟨a,⟨ha,e⟩,_⟩ := hg.2 _ (clsA x hx)
    rwa [read_spec hg e]
  have count := (davis ad subU).resolve_right
    (no_perfect ad hk subU types (fun x y a b => inj _ _ (clsA x a) (clsA y b)))
  refine ⟨count,?_⟩
  obtain ⟨f,hf,i⟩ := count
  let addr := fun q (n : N M) => ∃ r, M.mem r q ∧ read M f r = n.v
  let index := fun q => pick 0 (Least (addr q))
  have di : V (base M) (fun q => (index q).v) := by
    apply Num.v
    unfold index
    apply Num.pick
    unfold Least addr
    fd
  have hit (q) (hq : M.mem q A) : addr q (index q) := by
    have ex : ∃ n, addr q n := by
      obtain ⟨x,rfl⟩ := (mem_quot _ _).mp (hA _ hq)
      have hu := (M.union_spec _ _).mpr ⟨_,hq,cls_self x⟩
      obtain ⟨z,⟨hz,e⟩,_⟩ := hf.2 _ hu
      exact ⟨⟨z,hz⟩,x.v,cls_self x,read_spec hf e⟩
    obtain ⟨n,hn⟩ := least_exists (p:=addr q) (by unfold addr; fd) ex
    have e : index q = n := pick_spec hn (fun _ k => anti (k.le hn.1) (hn.le k.1))
    rw [e]; exact hn.1

  obtain ⟨t,ht,k⟩ := graph_exists_on A (B:=fun a => M.mem a M.omega) di
    (fun q _ => (index q).ok)
  refine ⟨t,ht,?_⟩
  intro q r hq hr e
  rw [read_spec ht (k _ hq),read_spec ht (k _ hr)] at e
  obtain ⟨x,hx,ex⟩ := hit q hq
  obtain ⟨y,hy,ey⟩ := hit r hr
  have hux := (M.union_spec _ _).mpr ⟨_,hq,hx⟩
  have huy := (M.union_spec _ _).mpr ⟨_,hr,hy⟩
  obtain rfl := i x y hux huy (ex.trans (e.trans ey.symm))
  let b : Real M := ⟨x,(M.power_spec _ _).mp (subU x hux)⟩
  exact (class_of_member (x:=b) (hA q hq) hx).trans
    (class_of_member (x:=b) (hA r hr) hy).symm

end InvariantsUniversality.Chapter6.InternalJ
