import NativeHostRows1634

/-! Add a fresh outer row with a prescribed payload. In particular
one selected row can contain all of omega-one. -/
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

variable {F Z : V.obj}

theorem single_data (h : V.mem i v.c) (z : V.sub Z V.omegaTwo) (l : V.AtMost Z V.omegaOne) :
    ∃ r, Data V v.c V.omegaTwo V.omegaOne (V.singleton i) r ∧
      ∀ x, V.mem x Z → V.atPair r i x := by
  obtain ⟨r,g⟩ := V.cartesian (V.singleton i) Z
  have j := finite_low (V.finite_single i) (inf_one V)
  refine ⟨r,⟨?_,j,?_,product_low g (inf_one V) j l⟩,?_⟩
  · intro x hx
    rwa [(V.singleton_iff_mem _ _).mp hx]
  · intro t ht
    obtain ⟨_,_,u,b,e⟩ := (g _).mp ht
    exact ⟨_,_,u,z _ b,e⟩
  · exact fun _ h => (g _).mpr ⟨_,_,(V.singleton_iff_mem _ _).mpr rfl,h,rfl⟩

theorem insert_outer (hp : D.plain.valid p) (h : V.mem i v.c) (a : ¬V.mem i (rowsOf V p))
    (z : V.sub Z V.omegaTwo) (l : V.AtMost Z V.omegaOne) :
    ∃ q, Refines D.plain q p ∧ dom V q = dom V p ∧ pts V q = pts V p ∧
      ∀ x, V.mem x Z → V.atPair (allPts V q) i x := by
  have b := pieces hp
  have w := row_data (inf_one V) V.laws.omegaTwo_spec b.outer
  obtain ⟨r,y,f⟩ := single_data h z l
  have n := valid_row (inf_one V) V.laws.omegaTwo_spec (w.join (inf_one V) y)
  have lock := match_join (d:=rowsOf V p) (r:=allPts V p) y
    (fun _ u j => (a ((V.singleton_iff_mem _ _).mp j ▸ u)).elim)
  have t : Refines (Outer v)
      (V.ordered (join V (rowsOf V p) (V.singleton i)) (join V (allPts V p) r)) (upper V p) :=
    ⟨n,b.outer,_,_,_,_,rfl,row_eq b.outer,lock⟩
  refine ⟨_,build_le hp (self b.first) t (self b.inner)
    (by rw [π₁_pair]; exact fun _ e => lock.2.1 _ (b.incl _ e)),?_⟩
  simp only [dom,pts,allPts,lower,upper,mk,arg,res,π₀_pair,π₁_pair]
  exact ⟨trivial,trivial,fun _ hx => (join_iff _ _ _ _).mpr (.inr (f _ hx))⟩

def FullRow (V : ZFCModel.{0}) (p i : V.obj) :=
  ∀ x, V.mem x V.omegaOne → V.atPair (allPts V p) i x

theorem FullRow.down (s : FullRow V p i) (l : Refines D.plain q p) :
    FullRow V q i := fun _ h => (row_le (pieces_le l).2.1).2.1 _ (s _ h)

theorem unseen (hp : D.plain.valid p) (m : V.Map F V.omegaTwo v.c) (j : V.InjOn F V.omegaTwo)
    (s : V.AtMost Z V.omegaOne) :
    ∃ u, V.mem u V.omegaTwo ∧ ¬V.mem (V.app F u) Z ∧
      ∃ q, Refines D.plain q p ∧ FullRow V q (V.app F u) := by
  have f := (row_data (inf_one V) V.laws.omegaTwo_spec (pieces hp).outer).dom
  obtain ⟨u,hu,no⟩ := choose_unseen m j (join_bound (inf_one V) s f)
  obtain ⟨q,l,_,_,b⟩ := insert_outer hp (m.2 _ hu).1
    (fun h => no ((join_iff _ _ _ _).mpr (.inr h)))
    (V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1) (V.refl_bound _)
  exact ⟨u,hu,fun h => no ((join_iff _ _ _ _).mpr (.inl h)),q,l,b⟩

theorem gap (n : V.Next k K) (s : V.AtMost Z k) : ∃ x, V.mem x K ∧ ¬V.mem x Z := by
  by_contra no
  exact smaller n.1 n.2.1 (IU16410.ZFCModel.trans (sub_bound
    (fun _ h => Classical.byContradiction fun b => no ⟨_,h,b⟩)) s)

theorem fresh_both (hp : D.plain.valid p) :
    ∃ j, V.mem j v.c ∧ ¬V.mem j (rowsOf V p) ∧ ¬V.mem j (dom V p) := by
  have a := pieces hp
  have b := (row_data (inf_one V) V.laws.omegaTwo_spec a.outer).dom
  have c := (row_data ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec a.inner).dom
  have d := join_bound (inf_two V)
    (IU16410.ZFCModel.trans b (sub_bound (V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1)))
    (IU16410.ZFCModel.trans c (sub_bound (inf_sub (inf_two V))))
  obtain ⟨x,hx,u⟩ := gap v.third.1 d
  exact ⟨x,hx,fun g => u ((join_iff _ _ _ _).mpr (.inl g)),
    fun g => u ((join_iff _ _ _ _).mpr (.inr g))⟩
end Lock
end
end IU1634.Native
