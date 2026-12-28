import IU13BLineAlgebra

namespace IU13B.ModelBT.Line.Cuts
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {L : Line M} {P S f m W F x y z : M.obj}
set_option maxHeartbeats 2000000

open IU16410.SINMetric IU16411 IU1796.Ground IU1796.History

variable {O I G : M.obj}
theorem complete (c : OrderedLaws M S f m W O) (j : StrictPart M S W G)
    (b : SupremumProperty M S W) (A : M.obj) (sub : M.sub A S) (ne : ∃ x, M.mem x A)
    (bound : ∃ u, M.mem u S ∧ ∀ x, M.mem x A → x = u ∨ M.atPair G x u) :
    ∃ r, M.mem r S ∧ (∀ x, M.mem x A → x = r ∨ M.atPair G x r) ∧
      ∀ u, M.mem u S → (∀ x, M.mem x A → x = u ∨ M.atPair G x u) → r = u ∨ M.atPair G r u := by
  obtain ⟨u,hu,a⟩ := bound
  obtain ⟨r,hr,v,l⟩ := b A sub ne
    ⟨u,hu,fun x hx => (strict_iff c j (sub _ hx) hu).mp (a _ hx)⟩
  exact ⟨r,hr,fun x hx => (strict_iff c j (sub _ hx) hr).mpr (v _ hx),
    fun y hy f => (strict_iff c j hr hy).mpr (l y hy fun x hx =>
      (strict_iff c j (sub _ hx) hy).mp (f _ hx))⟩

theorem valid (r : FieldLaws M S f m O I) (c : OrderedLaws M S f m W O)
    (j : StrictPart M S W G) (b : SupremumProperty M S W) (pos : M.atPair W O I) :
    (Line.mk S O I f m G : Line M).Valid := by
  let R : Line M := ⟨S,O,I,f,m,G⟩
  obtain ⟨P,p,a⟩ := r.addition
  obtain ⟨V,v,k⟩ := r.product
  have eq : V = P := M.laws.ext V P fun x => (v x).trans (p x).symm
  subst V
  have po : R.lt R.z R.o := (j.2 _ _ r.zero r.one).mpr ⟨pos,r.distinct.symm⟩
  have ir : ∀ x, M.mem x S → ¬M.atPair G x x :=
    fun x hx e => ((j.2 x x hx hx).mp e).2 rfl
  refine ⟨r.zero,r.one,po,⟨P,p,a,k,fun _ h => (p _).mpr (j.1 _ h)⟩,
    r.addComm,r.mulComm,r.addZero,r.mulOne,r.negate,r.invert,r.addAssoc,r.mulAssoc,r.distrib,
    ir,fun _ _ => strict_total c j,fun _ _ _ => strict_trans c j,
    fun _ _ _ => shift r c j,fun _ _ => positive r c j,complete c j b,?_⟩
  exact unbounded (L := R) p a r.zero r.one po r.addZero r.addComm (r.negate _ r.one)
    r.addAssoc ir (fun _ _ => strict_total c j) (fun _ _ _ => strict_trans c j)
    (fun _ _ _ => shift r c j) (complete c j b)

/-- An ordered complete Archimedean real field, including the internal
operation tables and internal Archimedean sequence, with no GCH premise. -/
theorem line (M : ZFCModel.{0}) : ∃ L : Line M, L.Valid := by
  obtain ⟨Q,R,f,g,w,z⟩ := coefficients M
  let s : ScalarSystem M := ⟨Q,R,f,g,w,z⟩
  obtain ⟨S,t⟩ := signed M s.Q s.R
  obtain ⟨a,d,W,v⟩ := real_line s t
  obtain ⟨G,j⟩ := strict_part M S W
  have r := v.field
  refine ⟨_,valid r v.ordered j v.complete ?_⟩
  exact (v.order.2 _ _ r.zero r.one).mpr ⟨1,
    (r.addComm _ _ r.zero r.one).trans (r.addZero _ r.one)⟩

end IU13B.ModelBT.Line.Cuts
