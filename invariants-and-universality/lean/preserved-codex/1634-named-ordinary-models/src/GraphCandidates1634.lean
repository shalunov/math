import GraphRoof1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t q p f r u J F X A D O H K Y I L : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t)

def Candidates (C : Comparison P O H) (I q L : ZFSet.{u}) :=
  relation I C.graph.carrier (fun i p => RegularGraph M p ∧
    UnderBase M P.locked.orderCode p q ∧ pair i p ∈ L)

theorem candidates_sub : Candidates C I q L ⊆ prod I C.graph.carrier := by
  unfold Candidates relation
  exact fun _ t => (mem_sep.mp t).1

def HorizontalOrder (C : Comparison P O H) (W : ZFSet.{u}) :=
  relation W W (fun x y => x = y ∨ ∃ i ∈ M, ∃ p ∈ M, ∃ j ∈ M, ∃ q ∈ M,
    x = pair i p ∧ y = pair j q ∧ FrontTop M b p q ∧
    (i = j → ¬ CompatibleAt M C.graph.carrier C.graph.orderCode p q))

set_option maxHeartbeats 4000000 in
include B v in
theorem candidates_in (C : Comparison P O H) (im : AtMost M a I) (qm : q ∈ M) (lm : L ∈ M) :
    Ranked M (Candidates C I q L) ∧ HorizontalOrder C (Candidates C I q L) ∈ M := by
  have u := B.space
  have cm := C.graph.carrier_mem
  have z := B.transitive B.nat omega_zero
  have a := ((two qm lm).cons P.locked.order_mem).cons z
  have t := (a.cons cm).cons im.1
  have m : Candidates C I q L ∈ M := by
    apply relation_mem u im.1 cm a
    simp only [RegularGraph,Shadow,Part,Normal,Pieces,UnderBase]
    space_def u t
  have w := (((two cm C.graph.order_mem).cons z).cons v.second.1)
  have h := (w.cons m).cons m
  have k := (v.steps B).2
  have j := stage_size B v C
  have r := Ranked.mul B (k.1.base.rank im.1 im.2) ((k.2.square B).rank j.1 j.2)
  refine ⟨Ranked.subset B r m candidates_sub,?_⟩
  apply relation_mem u m m w
  simp only [FrontTop,Shadow,Part,CompatibleAt,TopBelow,TopRow,RowLe,OnPairs,Locks]
  space_def u h

theorem order_at {i j W} (h : pair (pair i p) (pair j q) ∈ HorizontalOrder C W) :
    (i = j ∧ p = q) ∨ (FrontTop M b p q ∧
      (i = j → ¬ CompatibleAt M C.graph.carrier C.graph.orderCode p q)) := by
  rcases (rel_mem.mp h).2.2 with e|⟨_,_,_,_,_,_,_,_,e,f,a⟩
  · exact .inl (pair_inj.mp e)
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp f
  exact .inr a

include B in
theorem top_at {i j W} (h : pair (pair i p) (pair j q) ∈ HorizontalOrder C W)
    (t : p ∈ C.graph.carrier) : FrontTop M b p q := by
  rcases order_at h with ⟨_,rfl⟩|e
  · exact front_top_mono B (C := C) (C.graph.refl ⟨_,t⟩)
  exact e.1

include B v in
theorem horizontal_size (k : Horizontals C) (im : AtMost M a I)
    (dm : D ∈ M) (sub : D ⊆ Candidates C I q L) (t : LinearOn (HorizontalOrder C (Candidates C I q L)) D) :
    Below M D a := by
  have s := stage_size B v C
  refine fibre_bound B (v.steps B).2.1.base im ((v.steps B).2.2.square B |>.rank s.1 s.2)
    dm (fun _ e => candidates_sub (sub e)) ?_
  intro i _ E em f
  have m {p} (a : p ∈ E) := (f _).mp a
  apply k _ em
  · refine ⟨fun _ l => (m l).1,?_⟩
    intro p r u w s a b
    have y := C.graph.down C.graph.carrier_mem s.property
    rcases t _ (m u).2 _ (m w).2 with h|h
    · exact Subtype.ext ((order_at h).resolve_right
        (fun z => z.2 rfl ⟨_,y,s.property,a,b⟩)).2
    exact Subtype.ext ((order_at h).resolve_right
      (fun z => z.2 rfl ⟨_,y,s.property,b,a⟩)).2.symm
  · exact fun _ l => (rel_mem.mp (sub (m l).2)).2.2.1
  exact fun _ l _ u => (t _ (m l).2 _ (m u).2).imp
    (fun e => top_at B e (m l).1) (fun e => top_at B e (m u).1)

end IU1634.Internal
