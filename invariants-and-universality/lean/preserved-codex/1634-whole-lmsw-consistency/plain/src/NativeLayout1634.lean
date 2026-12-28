import NativeLayerCollapse1634

/-! Exact projections of a plain condition: Cohen, outer rows, inner rows. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}
variable {v : Scale V} {D : Orders v}

abbrev lead (V : ZFCModel.{0}) (p : V.obj) := π₀ V p
abbrev upper (V : ZFCModel.{0}) (p : V.obj) := arg V p
abbrev lower (V : ZFCModel.{0}) (p : V.obj) := res V p
abbrev dom (V : ZFCModel.{0}) (p : V.obj) := π₀ V (lower V p)
abbrev pts (V : ZFCModel.{0}) (p : V.obj) := π₁ V (lower V p)
abbrev rowsOf (V : ZFCModel.{0}) (p : V.obj) := π₀ V (upper V p)
abbrev allPts (V : ZFCModel.{0}) (p : V.obj) := π₁ V (upper V p)
abbrev mk (V : ZFCModel.{0}) (c u l : V.obj) := V.ordered c (V.ordered u l)

structure Pieces (D : Orders v) (p : V.obj) : Prop where
  first : D.few.valid (lead V p)
  outer : (Outer v).valid (upper V p)
  inner : (Inner v).valid (lower V p)
  incl : V.sub (pts V p) (allPts V p)
  eq : p = mk V (lead V p) (upper V p) (lower V p)

theorem pieces (h : D.plain.valid p) : Pieces D p := by
  obtain ⟨x,y,i,j,rfl⟩ := h
  obtain ⟨a,b,e,t⟩ := unpack j
  constructor
  · simpa only [lead,π₀_pair] using i
  · simpa only [upper,arg,π₁_pair] using a
  · simpa only [lower,res,π₁_pair] using b
  · simpa only [pts,lower,res,allPts,upper,arg,π₁_pair] using t
  · simp only [mk,lead,upper,lower,arg,res,π₀_pair,π₁_pair]
    exact congrArg _ e

theorem build {c u l : V.obj} (x : D.few.valid c) (y : (Outer v).valid u)
    (z : (Inner v).valid l) (s : V.sub (π₁ V l) (π₁ V u)) : D.plain.valid (mk V c u l) :=
  pair_valid.mpr ⟨x,compose y z s⟩

theorem pieces_le (h : Refines D.plain p q) :
    Refines D.few (lead V p) (lead V q) ∧ Refines (Outer v) (upper V p) (upper V q) ∧
      Refines (Inner v) (lower V p) (lower V q) := by
  have x := (pieces h.1).eq
  have y := (pieces h.2.1).eq
  rw [x,y] at h
  have z := pair_refines.mp h
  have r := projection z.2
  simp only [π₀_pair,π₁_pair] at r
  exact ⟨z.1,r⟩

theorem build_le {c u l : V.obj} (h : D.plain.valid p)
    (x : Refines D.few c (lead V p)) (y : Refines (Outer v) u (upper V p))
    (z : Refines (Inner v) l (lower V p)) (s : V.sub (π₁ V l) (π₁ V u)) :
    Refines D.plain (mk V c u l) p := by
  have eq := (pieces h).eq
  rw [eq] at h ⊢
  have q := (pair_valid.mp h).2
  apply pair_refines.mpr
  exact ⟨x,compose y.1 z.1 s,q,_,_,_,_,rfl,rfl,y.2.2,z.2.2⟩

theorem above (h : D.plain.valid p) (w : Refines (Outer v) q (upper V p)) :
    ∃ r, Refines D.plain r p ∧ upper V r = q := by
  have a := pieces h
  have s : V.sub (pts V p) (π₁ V q) := fun _ t => (row_le w).2.1 _ (a.incl _ t)
  exact ⟨_,build_le h (self a.first) w (self a.inner) s,
    by simp only [upper,mk,arg,π₀_pair,π₁_pair]⟩

def Normal (V : ZFCModel.{0}) (p : V.obj) := V.sub (dom V p) (rowsOf V p)

theorem normalize (h : D.plain.valid p) : ∃ q, Refines D.plain q p ∧ Normal V q := by
  have a := pieces h
  have b := row_data (inf_one V) V.laws.omegaTwo_spec a.outer
  have c := row_data ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec a.inner
  let d := join V (rowsOf V p) (dom V p)
  have s : V.sub (rowsOf V p) d := fun _ h => (join_iff _ _ _ _).mpr (.inl h)
  have w : Data V v.c V.omegaTwo V.omegaOne d (allPts V p) := by
    refine ⟨fun _ m => ((join_iff _ _ _ _).mp m).elim (b.sub _) (c.sub _),
      join_bound (inf_one V) b.dom (IU16410.ZFCModel.trans c.dom (sub_bound (inf_sub (inf_one V)))),
      ?_,b.size⟩
    intro t ht
    obtain ⟨_,_,i,j,k⟩ := b.edge _ ht
    exact ⟨_,_,s _ i,j,k⟩
  have l : Refines (Outer v) (V.ordered d (allPts V p)) (upper V p) :=
    ⟨valid_row (inf_one V) V.laws.omegaTwo_spec w,a.outer,_,_,_,_,rfl,row_eq a.outer,
     s,fun _ h => h,fun _ _ _ _ _ _ _ => Iff.rfl⟩
  refine ⟨_,build_le h (self a.first) l (self a.inner) (by rw [π₁_pair]; exact a.incl),?_⟩
  simp only [Normal,dom,rowsOf,upper,lower,arg,res,mk,π₀_pair,π₁_pair]
  exact fun _ i => (join_iff _ _ _ _).mpr (.inr i)

theorem outer_closed (v : Scale V) : ClosedAt (Outer v) V.omegaOne := by
  intro p hp A sz h l
  by_cases has : ∃ x, V.mem x A
  swap
  · exact ⟨_,self hp,fun _ j => (has ⟨_,j⟩).elim⟩
  obtain ⟨_,i⟩ := has
  obtain ⟨_,_,_,_,u⟩ := row_fusion (inf_one V) V.laws.omegaTwo_spec sz
    (f:=id) (fun j => j) ⟨fun _ w => (h _ w).1,l⟩
  exact ⟨_,(u _ i).trans (h _ i),u⟩

end Lock
end
end IU1634.Native
