import ThinIntersections1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t p A R D S q C U E T V Y i j : ZFSet.{u}} {P : Plain M a b c}

def SharedLocks (b D S E T : ZFSet.{u}) :=
  ∀ i ∈ D, i ∈ E → ∀ j ∈ D, j ∈ E → i ≠ j → ∀ x ∈ b,
    (pair i x ∈ S ∧ pair j x ∈ S) ↔ (pair i x ∈ T ∧ pair j x ∈ T)

def ComparableRows (b A R C U : ZFSet.{u}) := Locks b A R C U ∨ Locks b C U A R

theorem ComparableRows.symm (l : ComparableRows b A R C U) : ComparableRows b C U A R := Or.symm l

theorem ComparableRows.shared (l : ComparableRows b A R C U) : SharedLocks b A R C U := by
  intro i h h' j k k' ne x m
  exact l.elim (fun a => a.2.2 i h' j k' ne x m) (fun a => (a.2.2 i h j k ne x m).symm)

include B in
theorem pair_dispute (v : Levels M l a b c t) (w : Pow M b V)
    (h : Form P p A R D S) (k : Form P q C U E T)
    (r : Raw p A R D S ∈ Y) (s : Raw q C U E T ∈ Y)
    (d : D ⊆ A) (e : E ⊆ C) (l : ComparableRows b A R C U)
    (n : ¬ SharedLocks b D S E T) :
    let X := DoubleCells c V
    Dispute X (relation Y X (PairedMark M b false)) (relation Y X (PairedMark M b true))
      (Raw p A R D S) (Raw q C U E T) := by
  by_contra no
  apply n
  intro i u u' j t t' ne
  have im := B.transitive h.inner u
  have jm := B.transitive h.inner t
  have bm := v.second.1
  have sm := h.thin
  let W := ZFSet.sep (fun x => pair i x ∈ S ∧ pair j x ∈ S) b
  have wm : W ∈ M := B.sep bm (by internal_def)
  have cp : RecordsBoth M b S i j W := fun x _ a => mem_sep.trans (and_iff_right a)
  have sub : W ⊆ b := fun _ a => (mem_sep.mp a).1
  have grow (x) (_ : x ∈ M) (m : x ∈ W) : pair i x ∈ U := by
    obtain ⟨b,s,t₁⟩ := mem_sep.mp m
    exact ((l.shared i (d u) (e u') j (d t) (e t') ne x b).mp ⟨h.agrees s,h.agrees t₁⟩).1
  obtain ⟨Z,zm,_,o,f⟩ := h.second.2.2.2 i u
  have sz := (v.steps B).1.reduce B zm o
  have dz : W ⊆ Z := fun x m => (f _ (sub m)).mpr (mem_sep.mp m).2.1
  obtain ⟨F,fm,ff⟩ := B.compose wm B.nat (B.below_sub wm zm dz) sz
  have m := B.space.pairing im jm
  have cell := pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨h.second.1 u,h.second.1 t⟩,(w.2 _).mpr ⟨wm,sub⟩⟩
  have eq : RecordsBoth M b T i j W := by
    by_contra a
    exact no ⟨_,cell,rel_mem.mpr ⟨r,cell,_,h.outer,_,h.top,_,h.inner,_,h.thin,h.pieces B,
      _,m,_,wm,rfl,_,im,_,jm,rfl,u,t,ne,cp⟩,rel_mem.mpr
      ⟨s,cell,_,k.outer,_,k.top,_,k.inner,_,k.thin,k.pieces B,_,m,_,wm,rfl,_,im,_,jm,rfl,
        u',t',ne,grow,⟨F,fm,B.coding B.nat ff⟩,a⟩⟩
  exact fun x a => (cp x (B.transitive bm a) a).symm.trans (eq x (B.transitive bm a) a)

include B in
theorem pair_tests (v : Levels M l a b c t) (ym : Y ∈ M) (sub : Y ⊆ P.full.carrier) :
    ∃ X F H, Tests M a Y X F H ∧ ∀ p A R D S q C U E T,
      Raw p A R D S ∈ Y → Raw q C U E T ∈ Y →
      Form P p A R D S → Form P q C U E T → D ⊆ A → E ⊆ C →
      ComparableRows b A R C U → ¬ SharedLocks b D S E T →
      Dispute X F H (Raw p A R D S) (Raw q C U E T) := by
  obtain ⟨V,w⟩ := B.space.power v.second.1
  have r := v.bc B
  have rx := Ranked.mul B (Ranked.mul B r.2 r.2) (Ranked.power B r.1 w)
  have m := paired_mem B ym rx.1 v.second.1
  refine ⟨_,_,_,⟨rx,m false,m true,pair_ban_width B v sub w,pair_sign_width B v ym sub w,?_⟩,
    fun _ _ _ _ _ _ _ _ _ _ i j u t => pair_dispute B v w u t i j⟩
  intro p a z t l n
  obtain ⟨_,_,_,_,_,rfl,_⟩ := to_form P (sub a)
  obtain ⟨_,i,_,_,rfl⟩ := mem_prod.mp t
  obtain ⟨_,_,_,_,rfl⟩ := mem_prod.mp i
  exact (pair_raw (rel_mem.mp l).2.2).2.2.2.2.2 (pair_raw (rel_mem.mp n).2.2).2.2.2

end IU1634.Internal
