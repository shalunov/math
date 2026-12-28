import ThinBound1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b X O H : ZFSet.{u}}

def LinearOn (O D : ZFSet.{u}) := ∀ x ∈ D, ∀ y ∈ D, pair x y ∈ O ∨ pair y x ∈ O

def Reached (M H D i : ZFSet.{u}) := ∃ x ∈ M, x ∈ D ∧ pair i x ∈ H

def AdvanceAt (M b H O D x : ZFSet.{u}) :=
  (∀ y ∈ M, y ∈ D → pair x y ∈ O) ∧
    ∃ i ∈ M, i ∈ b ∧ ¬ Reached M H D i ∧ (∀ j ∈ M, j ∈ i → Reached M H D j) ∧ pair i x ∈ H

include B in
theorem chain_schedule (v : StepBound M a b) (r : Ranked M X) (om : O ∈ M) (hm : H ∈ M)
    (rf : ∀ x ∈ X, pair x x ∈ O)
    (extend : ∀ D ∈ M, D ⊆ X → LinearOn O D → Below M D a →
      ∀ i ∈ b, ∃ x ∈ X, pair i x ∈ H ∧ ∀ y ∈ D, pair x y ∈ O) :
    ∃ D ∈ M, D ⊆ X ∧ LinearOn O D ∧ ∀ i ∈ b, ∃ x ∈ D, pair i x ∈ H := by
  obtain ⟨V,q⟩ := B.space.power r.1
  have xm := r.1
  have bm := v.mem
  have o := v.next.2.1.1
  let I := ZFSet.sep (fun D => ∃ x ∈ M, x ∈ X ∧ AdvanceAt M b H O D x) V
  have im : I ∈ M := B.sep q.1 (by unfold AdvanceAt Reached; internal_def)
  let L := relation I X (AdvanceAt M b H O)
  have lm : L ∈ M := B.rel im xm (by unfold AdvanceAt Reached; internal_def)
  obtain ⟨F,fm,f,h⟩ := Ranked.pick B r im lm (by
    intro D u
    obtain ⟨_,x,_,i,t⟩ := mem_sep.mp u
    exact ⟨x,i,rel_mem.mpr ⟨u,i,t⟩⟩)
  obtain ⟨Z,zm,z⟩ := B.cumulative bm o xm fm
  let W := fun i => PastRows M X Z i
  have single {j x y} (u : j ∈ b) (a : x ∈ X) (e : y ∈ X)
      (p : pair j x ∈ Z) (t : pair j y ∈ Z) : x = y :=
    func_single f ((z _ u _ a).mp p) ((z _ u _ e).mp t)
  have step {j i x y} (u : i ∈ b) (s : j ∈ i) (a : x ∈ X) (e : y ∈ X)
      (p : pair i x ∈ Z) (t : pair j y ∈ Z) : pair x y ∈ O :=
    (rel_mem.mp (h ((z _ u _ a).mp p))).2.2.1 _ (B.transitive xm e)
      (mem_sep.mpr ⟨e,j,B.transitive bm (o.1 _ u _ s),s,t⟩)
  have sub (i) : W i ⊆ X := fun _ t => (mem_sep.mp t).1
  have lin (i) (s : i ⊆ b) : LinearOn O (W i) := by
    intro x t y n
    obtain ⟨a,j,_,u,p⟩ := mem_sep.mp t
    obtain ⟨e,k,_,w,l⟩ := mem_sep.mp n
    rcases o.2.2 _ (s u) _ (s w) with d|d|d
    · exact .inr (step (s w) d e a l p)
    · subst k
      rw [single (s u) a e p l]
      exact .inl (rf _ e)
    exact .inl (step (s u) d a e p l)
  have reach : ∀ i ∈ b, ∃ j, (j ∈ i ∨ j = i) ∧ ∃ x ∈ X, pair j x ∈ Z ∧ pair i x ∈ H := by
    refine byOrdinal (C := fun i =>
      ∃ j, (j ∈ i ∨ j = i) ∧ ∃ x ∈ X, pair j x ∈ Z ∧ pair i x ∈ H) o ?_
    intro i u ih
    have m := B.transitive bm u
    have wm := B.past xm zm m
    by_cases d : Reached M H (W i) i
    · obtain ⟨x,_,a,t⟩ := d
      obtain ⟨e,j,_,l,p⟩ := mem_sep.mp a
      exact ⟨j,.inl l,x,e,p,t⟩
    have prev (j) (_ : j ∈ M) (e : j ∈ i) : Reached M H (W i) j := by
      obtain ⟨k,l,x,a,p,t⟩ := ih _ e
      have ki : k ∈ i := l.elim (fun s => o.2.1 _ u _ e _ s) (fun s => s.symm ▸ e)
      exact ⟨x,B.transitive xm a,mem_sep.mpr ⟨a,k,B.transitive m ki,ki,p⟩,t⟩
    let R := relation i X (fun j x => pair j x ∈ Z)
    have rm : R ∈ M := B.rel m xm (by internal_def)
    have sm : Below M (W i) a := by
      refine B.image_bound v.base m wm rm (B.short v.next v.base.mem bm u) ?_ ?_
      · intro j x y e l
        obtain ⟨a,w,r⟩ := rel_mem.mp e
        obtain ⟨_,q,t⟩ := rel_mem.mp l
        exact single (o.1 _ u _ a) w q r t
      intro x e
      obtain ⟨a,j,_,l,p⟩ := mem_sep.mp e
      exact ⟨j,l,rel_mem.mpr ⟨l,a,p⟩⟩
    obtain ⟨x,a,g,t⟩ := extend _ wm (sub _) (lin i (fun _ t => o.1 _ u _ t)) sm i u
    have wi : W i ∈ I := mem_sep.mpr ⟨(q.2 _).mpr ⟨wm,sub _⟩,x,B.transitive xm a,a,
      (fun _ _ j => t _ j),i,m,u,d,prev,g⟩
    obtain ⟨y,k,_⟩ := f.2 _ wi
    obtain ⟨_,e,_,j,_,ju,n,p,l⟩ := rel_mem.mp (h k)
    have eq : j = i := (o.2.2 _ ju _ u).elim
      (fun a => (n (prev _ (B.transitive bm ju) a)).elim)
      (fun a => a.resolve_right (fun b => d (p i m b)))
    exact ⟨i,.inr rfl,y,e,(z _ u _ e).mpr k,eq ▸ l⟩
  refine ⟨_,B.past xm zm bm,sub b,lin b (fun _ t => t),?_⟩
  intro i u
  obtain ⟨j,t,x,a,p,l⟩ := reach _ u
  have k : j ∈ b := t.elim (fun s => o.1 _ u _ s) (fun s => s.symm ▸ u)
  exact ⟨_,mem_sep.mpr ⟨a,j,B.transitive bm k,k,p⟩,l⟩

end IU1634.Internal
