import WordIndex1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b X O Y : ZFSet.{u}}

def TaggedOrder (M O p q : ZFSet.{u}) := p = q ∨
  ∃ i ∈ M, ∃ x ∈ M, ∃ j ∈ M, ∃ y ∈ M,
    p = pair i x ∧ q = pair j y ∧ ¬ x = y ∧ pair x y ∈ O

theorem tagged_order {p q i j x y} (u : TaggedOrder M O p q)
    (h : p = pair i x) (k : q = pair j y) : (i = j ∧ x = y) ∨ (x ≠ y ∧ pair x y ∈ O) := by
  rcases u with rfl|⟨_,_,_,_,_,_,_,_,s,t,w⟩
  · exact .inl (pair_inj.mp (h.symm.trans k))
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (h.symm.trans s)
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (k.symm.trans t)
  exact .inr w

include B in
theorem maximal_chain (v : StepBound M a b) (r : Ranked M X) (om : O ∈ M)
    (rf : ∀ x ∈ X, pair x x ∈ O)
    (limit : ∀ D ∈ M, D ⊆ X → LinearOn O D → Below M D a) :
    ∃ D, AtMost M a D ∧ D ⊆ X ∧ LinearOn O D ∧
      ∀ x ∈ X, (∀ y ∈ D, pair x y ∈ O) → x ∈ D := by
  have bm := v.mem
  have rx := Ranked.mul B ((v.square B).rank bm (B.idBound bm)) r
  let V := prod b X
  let R := relation V V (TaggedOrder M O)
  let H := relation b V (fun i z => ∃ x ∈ M, z = pair i x)
  have rm : R ∈ M := B.rel rx.1 rx.1 (by unfold TaggedOrder; internal_def)
  have hm : H ∈ M := B.rel bm rx.1 (by internal_def)
  let proj := fun (Y : ZFSet.{u}) => ZFSet.sep (fun x => ∃ i ∈ M, pair i x ∈ Y) X
  have pm {Y} (m : Y ∈ M) : proj Y ∈ M := B.sep r.1 (by internal_def)
  have s (Y) : proj Y ⊆ X := fun _ t => (mem_sep.mp t).1
  have lin {Y} (d : LinearOn R Y) : LinearOn O (proj Y) := by
    intro x t y u
    obtain ⟨a,_,_,p⟩ := mem_sep.mp t
    obtain ⟨_,_,_,q⟩ := mem_sep.mp u
    by_cases e : x = y
    · exact .inl (e ▸ rf x a)
    rcases d _ p _ q with l|l
    · exact .inl ((tagged_order (rel_mem.mp l).2.2 rfl rfl).resolve_left (fun g => e g.2)).2
    exact .inr ((tagged_order (rel_mem.mp l).2.2 rfl rfl).resolve_left (fun g => e g.2.symm)).2
  by_contra no
  obtain ⟨Y,ym,sub,d,t⟩ := chain_schedule B v rx rm hm
    (fun _ a => rel_mem.mpr ⟨a,a,.inl rfl⟩) (by
      intro Y m k l _ i u
      have h := pm m
      have small := limit _ h (s Y) (lin l)
      have next : ∃ x ∈ X, (∀ y ∈ proj Y, pair x y ∈ O) ∧ x ∉ proj Y := by
        by_contra z
        exact no ⟨_,⟨h,small⟩,s Y,lin l,fun x a f => Classical.byContradiction fun n => z ⟨x,a,f,n⟩⟩
      obtain ⟨x,a,f,n⟩ := next
      have im := B.transitive bm u
      have xm := B.transitive r.1 a
      have p := pair_mem_prod.mpr ⟨u,a⟩
      refine ⟨_,p,rel_mem.mpr ⟨u,p,x,xm,rfl⟩,?_⟩
      intro z q
      obtain ⟨j,b,y,c,rfl⟩ := mem_prod.mp (k q)
      have jm := B.transitive bm b
      have e : y ∈ proj Y := mem_sep.mpr ⟨c,j,jm,q⟩
      exact rel_mem.mpr ⟨p,k q,.inr ⟨_,im,_,xm,_,jm,_,B.transitive r.1 c,rfl,rfl,
        fun g => n (g.symm ▸ e),f y e⟩⟩)
  have m := pm ym
  have small := limit _ m (s Y) (lin d)
  let F := relation (proj Y) b (fun x i => pair i x ∈ Y)
  have fm : F ∈ M := B.rel m bm (by internal_def)
  apply v.next.2.1.2 _ v.next.1
  refine B.image_bound v.base m bm fm small ?_ ?_
  · intro x i j p q
    have pi := (rel_mem.mp p).2.2
    have qj := (rel_mem.mp q).2.2
    have aux {i j} (h : pair (pair i x) (pair j x) ∈ R) : i = j :=
      ((tagged_order (rel_mem.mp h).2.2 rfl rfl).resolve_right (fun u => u.1 rfl)).1
    exact (d _ pi _ qj).elim aux (fun u => (aux u).symm)
  intro i u
  obtain ⟨_,a,g⟩ := t _ u
  obtain ⟨_,_,x,_,rfl⟩ := rel_mem.mp g
  have b : x ∈ proj Y := mem_sep.mpr ⟨(pair_mem_prod.mp (sub a)).2,i,B.transitive bm u,a⟩
  exact ⟨x,b,rel_mem.mpr ⟨b,u,a⟩⟩

end IU1634.Internal
