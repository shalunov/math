import IU891NativeTail
import IU891InactiveBits

/-! Code the lifted open set by all tagged words which force membership. -/

open IU823FO
open InvariantsUniversality.Internal884
open InvariantsUniversality.Internal884.ZF
open InvariantsUniversality.Internal884.Column
noncomputable section

namespace IU891.Cover

universe u
attribute [local instance] IU891.ReverseZF.structureOf IU891.ReverseZF.zf
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4500

variable {M : Model.{u}} {I a b x y f U V W A D : M.obj}

variable {O w : M.obj}

/-- A single separated set of tagged words, covering all internal depths. -/
theorem tags (W : M.obj) :
    ∃ O, ∀ (n : N M) w, M.mem (M.ordered n.v w) O ↔
      M.sub w n.v ∧ Forced n.v w W := by
  obtain ⟨O,h⟩ := separation (prod M.omega (M.power M.omega))
    (fun t => ∃ i s, IsOP i s t ∧ Sub s i ∧ Forced i s W) (by iu884_formula)
  refine ⟨O,?_⟩
  intro n w
  change op n.v w ∈ₘ O ↔ Sub w n.v ∧ Forced n.v w W
  rw [h]
  constructor
  · rintro ⟨_,i,s,k,d⟩
    obtain ⟨rfl,rfl⟩ := InvariantsUniversality.Internal884.op_inj (op_spec.mp k)
    exact d
  · rintro ⟨s,d⟩
    exact ⟨op_mem.mpr ⟨n.ok,power_spec.mpr (sub_trans s (nat_sub n.v n.ok))⟩,
      _,_,op_spec.mpr rfl,s,d⟩

theorem hits (o : PrefixOpen W)
    (h : ∀ (n : N M) w, M.mem (M.ordered n.v w) O ↔ M.sub w n.v ∧ Forced n.v w W)
    (z : IU823FO.Real M) (hz : M.mem z.v W) : ∃ n, IU881.hit M O z.v n := by
  obtain ⟨i,hi,d⟩ := o.2 z.v hz
  let n : N M := ⟨i,hi⟩
  have a : Agree i z.v (cap z.v i) :=
    fun j hj => ((mem_cap _ _ _).trans (and_iff_left hj)).symm
  have k : Forced i (cap z.v i) W :=
    fun y hy u => d y hy (a.trans u)
  exact ⟨n,cap z.v i,(h n _).mpr ⟨cap_sub _ _,k⟩,cap_sub _ _,a⟩

theorem seen_iff
    (h : ∀ (n : N M) w, M.mem (M.ordered n.v w) O ↔ M.sub w n.v ∧ Forced n.v w W)
    (n : N M) (w : M.obj) :
    IU881.seen M O w n ↔ M.sub w n.v ∧ Forced n.v w W := by
  constructor
  · rintro ⟨s,i,l,t,ht,_,a⟩
    refine ⟨s,?_⟩
    intro y hy b
    have ag : Agree i.v w t := a
    exact ((h i t).mp ht).2 y hy (ag.symm.trans (b.mono (le_sub l)))
  · rintro ⟨s,d⟩
    exact ⟨s,n,IU823FO.refl n,w,(h n w).mpr ⟨s,d⟩,s,fun _ _ => Iff.rfl⟩

/-- The counted set is exactly the set of native seen words. -/
theorem seen_set
    (h : ∀ (n : N M) w, M.mem (M.ordered n.v w) O ↔ M.sub w n.v ∧ Forced n.v w W)
    (n : N M) :
    ∃ D, (∀ w, M.mem w D ↔ IU881.seen M O w n) ∧
      Sub D (M.power n.v) ∧ CylinderIn M.omega n.v D W := by
  obtain ⟨D,q⟩ := separation (M.power n.v) (fun w => Forced n.v w W) (by iu884_formula)
  refine ⟨D,?_,fun w hw => ((q w).mp hw).1,?_⟩
  · intro w
    exact (q w).trans ((and_congr_left fun _ => M.power_spec n.v w).trans
      (seen_iff h n w).symm)
  · rintro x hx ⟨w,hw,r⟩
    apply ((q w).mp hw).2 x hx
    exact fun j hj => (r j).trans (and_iff_left hj)

/-- Read a bona fide graph using native unique-value lookup. -/
theorem reads (g : MapOn f D A) (hx : M.mem x D) :
    edge f x (IU823FO.read M f x) := by
  obtain ⟨y,hy⟩ := g.2.1 x hx
  have e : IU823FO.read M f x = y :=
    pick_spec (p:=M.atPair f x) (edge_mem.mp hy)
      (fun z hz => g.2.2 x z y (edge_mem.mpr hz) hy)
  rw [e]
  exact hy

theorem read_embedding (m : N M) (e : Embeds D (M.power m.v)) :
    ∃ f, (∀ w, M.mem w D → M.sub (IU823FO.read M f w) m.v) ∧
      ∀ v w, M.mem v D → M.mem w D →
        IU823FO.read M f v = IU823FO.read M f w → v = w := by
  obtain ⟨f,g,k⟩ := e
  refine ⟨f,fun w hw => (M.power_spec _ _).mp (g.val (reads g hw)).2,?_⟩
  intro v w hv hw h
  exact k _ _ _ (reads g hv) (h.symm ▸ reads g hw)

end IU891.Cover
