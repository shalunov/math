import DecodedTable1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {K E S T F C P A H : ZFSet.{u}} (d : Tags M T S K F C)
    {e x y r : ZFSet.{u}}

include U d in
theorem label_side (hm : E ∈ M) (f : IsFunc E K H) (p : pair e r ∈ P)
    (a : ∀ e n, pair e n ∈ A → n ∈ omega)
    (l : pair r x ∈ Labels M T K S F C P A H) (h : pair e y ∈ H) :
    Side M F C P A e x y := by
  obtain ⟨u,_,s,sc,b,t⟩ := rel_mem.mp l
  obtain ⟨i,j⟩ := pair_mem_prod.mp (f.1 h)
  exact ⟨_,U.down d.domain u,_,U.down d.seq.1 sc,p,t,fun n _ v =>
    (b n (a e n v) _ j).mpr (.inl ⟨e,U.down hm i,p,v,h⟩)⟩

include d in
theorem side_forces {e' y'} (f : IsFunc E K H) (hm : e ∈ M)
    (p : pair e r ∈ P) (l : pair r x ∈ Labels M T K S F C P A H)
    (h : pair e y ∈ H) (s : Side M F C P A e' x y') :
    pair e' r ∈ P ∧ (e = e' → ∀ n ∈ omega, n ∈ M → pair e n ∈ A → y' = y) := by
  obtain ⟨_,_,b,bc,o,t⟩ := rel_mem.mp l
  obtain ⟨r',_,b',_,q,w,g⟩ := s
  obtain ⟨rfl,rfl⟩ := d.separate t w
  refine ⟨q,?_⟩
  rintro rfl n hn m u
  have k := (pair_mem_prod.mp (f.1 h)).2
  exact func_single ((d.seq.2 _).mp bc).2 (g n m u)
    ((o n hn y k).mpr (.inl ⟨e,hm,p,u,h⟩))

theorem same_two_faces {e e' r s} (a : pair e r ∈ faceGraph K 0)
    (b : pair e s ∈ faceGraph K 1) (c : pair e' r ∈ faceGraph K 0)
    (d : pair e' s ∈ faceGraph K 1) : e = e' := by
  obtain ⟨_,_,x,_,y,_,z,_,w,_,rfl,rfl⟩ := rel_mem.mp a
  obtain ⟨_,_,x',_,y',_,z',_,w',_,rfl,h⟩ := rel_mem.mp c
  obtain ⟨_,_,_,_,_,_,_,_,_,_,k,rfl⟩ := rel_mem.mp b
  obtain ⟨_,_,_,_,_,_,_,_,_,_,k',l⟩ := rel_mem.mp d
  exact pair_inj.mpr ⟨(pair_inj.mp k).1.trans
    ((pair_inj.mp l).1.trans (pair_inj.mp k').1.symm),h⟩

include U in
theorem four_agree (hw : omega ∈ M) (hm : quads K ∈ M)
    (tag : Tags M (triples K) S K F C) {A : Fin 4 → ZFSet.{u}} (ad : Addresses M K A)
    (f : IsFunc (quads K) K H) (h : pair e y ∈ H)
    (r x : Fin 4 → ZFSet.{u})
    (p : ∀ i, pair e (r i) ∈ faceGraph K i)
    (l : ∀ i, pair (r i) (x i) ∈ Labels M (triples K) K S F C (faceGraph K i) (A i) H)
    {y'} (z : Proposal M (quads K) F C (faceGraph K) A (quad (x 0) (x 1) (x 2) (x 3)) y') :
    y' = y := by
  obtain ⟨e',_,_,_,_,_,_,_,_,_,eq,v₀,v₁,v₂,v₃⟩ := z
  simp only [quad,tuple,pair_inj] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  have u := (pair_mem_prod.mp (f.1 h)).1
  have atSide (i) := side_forces tag f (U.down hm u) (p i) (l i) h (e' := e') (y' := y')
  have eq := same_two_faces (p 0) (p 1) (atSide 0 v₀).1 (atSide 1 v₁).1
  obtain ⟨i,n,v,t⟩ := ad.covers e u
  have s : Side M F C (faceGraph K i) (A i) e' (x i) y' := by
    match i with
    | 0 => exact v₀
    | 1 => exact v₁
    | 2 => exact v₂
    | 3 => exact v₃
  exact (atSide i s).2 eq n v (U.down hw v) t

end IU1634.Internal
