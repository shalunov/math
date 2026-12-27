import ModelCount16410
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410
open ZFCModel
universe u
variable {M : ZFCModel.{u}} {a b : M.N}

theorem count_tag {A T : M.obj} (i : M.obj) (h : ∀ z, M.mem z T ↔
    ∃ x, M.mem x A ∧ z = M.ordered i x) : M.Equinum T A := by
  obtain ⟨r,e⟩ := M.defineRel T A (fun z x => z=M.ordered i x) (by pa16410)
  obtain ⟨g,t⟩ := e.map fun z hz => by
    obtain ⟨x,m,q⟩ := (h z).mp hz
    exact ⟨x,m,q,fun _ _ p => (ordered_inj (M := M) (p.symm.trans q)).2⟩
  refine ⟨r,g,fun y z u v p => ?_,fun x m => ?_⟩
  · exact (t _ u).trans ((congrArg (M.ordered i) p).trans (t _ v).symm)
  · have m' := (h _).mpr ⟨x,m,rfl⟩
    exact ⟨_,m',(ordered_inj (M := M) (t _ m')).2.symm⟩

def Tags (M : ZFCModel.{u}) (A B T : M.obj) :=
  ∀ z, M.mem z T ↔ (∃ x, M.mem x A ∧ z = M.ordered M.empty x) ∨
    (∃ x, M.mem x B ∧ z = M.ordered M.one x)

theorem count_tags {A B T : M.obj} (u : M.Equinum A a.val) (v : M.Equinum B b.val)
    (p : Tags M A B T) : M.Equinum T (a+b).val := by
  obtain ⟨U,s⟩ := M.defineSet T (fun z => ∃ x, M.mem x A ∧ z = M.ordered M.empty x)
    (by pa16410)
  obtain ⟨V,t⟩ := M.defineSet T (fun z => ∃ x, M.mem x B ∧ z = M.ordered M.one x)
    (by pa16410)
  have l (z) : M.mem z U ↔ ∃ x, M.mem x A ∧ z = M.ordered M.empty x :=
    (s z).trans ⟨And.right,fun h => ⟨(p _).mpr (.inl h),h⟩⟩
  have r (z) : M.mem z V ↔ ∃ x, M.mem x B ∧ z = M.ordered M.one x :=
    (t z).trans ⟨And.right,fun h => ⟨(p _).mpr (.inr h),h⟩⟩
  apply count_union (eq_trans (count_tag _ l) u) (eq_trans (count_tag _ r) v)
  · intro z q d
    obtain ⟨_,_,e⟩ := (l z).mp q
    obtain ⟨_,_,f⟩ := (r z).mp d
    exact M.succ_ne _ (ordered_inj (M := M) (f.symm.trans e)).1
  exact fun z => (p z).trans (or_congr (l z).symm (r z).symm)

theorem mk_tags (M : ZFCModel.{u}) (A B : M.obj) : ∃ T, Tags M A B T := by
  let D := M.sUnion (M.pair A B)
  obtain ⟨U,h⟩ := M.cartesian M.two D
  obtain ⟨T,e⟩ := M.defineSet U (fun z => (∃ x, M.mem x A ∧ z=M.ordered M.empty x) ∨
    ∃ x, M.mem x B ∧ z=M.ordered M.one x) (by pa16410)
  refine ⟨T,fun z => (e z).trans ⟨And.right,fun p => ⟨?_,p⟩⟩⟩
  apply (h z).mpr
  rcases p with ⟨x,m,rfl⟩|⟨x,m,rfl⟩
  · exact ⟨_,_,(M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl))),
      (M.laws.union_spec _ _).mpr ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),m⟩,rfl⟩
  · exact ⟨_,_,(M.mem_succ _ _).mpr (.inr rfl),
      (M.laws.union_spec _ _).mpr ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),m⟩,rfl⟩

namespace Radius
def topN (q : Radius M) : M.N := ⟨q.num,q.numNat⟩
def botN (q : Radius M) : M.N := ⟨q.den,q.denNat⟩
theorem tp (q : Radius M) : 0 < q.topN := N.pos (fun h => q.numPos (congrArg N.val h))
theorem bp (q : Radius M) : 0 < q.botN := N.pos (fun h => q.denPos (congrArg N.val h))
def frac (pa : 0 < a) (pb : 0 < b) : Radius M :=
  ⟨a.val,b.val,a.nat,b.nat,fun e => pa.ne' (N.ext e),fun e => pb.ne' (N.ext e)⟩

theorem cmp (q r : Radius M) : q.le r ↔ q.topN*r.botN ≤ r.topN*q.botN := by
  constructor
  · rintro ⟨A,B,u,v,e⟩
    exact ZFCModel.trans (sym_bound (count_product (a := q.topN) (b := r.botN) u))
      (ZFCModel.trans e (small_of_equinum (count_product (a := r.topN) (b := q.botN) v)))
  · intro l
    obtain ⟨A,u⟩ := M.cartesian q.num r.den
    obtain ⟨B,v⟩ := M.cartesian r.num q.den
    exact ⟨A,B,u,v,ZFCModel.trans (small_of_equinum (count_product (a := q.topN)
      (b := r.botN) u)) (ZFCModel.trans l (sym_bound (count_product (a := r.topN)
        (b := q.botN) v)))⟩

theorem plus (q r s : Radius M) :
    q.sum r s ↔ s.topN = q.topN*r.botN + r.topN*q.botN ∧ s.botN = q.botN*r.botN := by
  constructor
  · rintro ⟨A,B,T,D,u,v,e,d,x,y⟩
    have c := count_tags (count_product (a := q.topN) (b := r.botN) u)
      (count_product (a := r.topN) (b := q.botN) v) e
    have l := count_product (a := q.botN) (b := r.botN) d
    exact ⟨le_antisymm (small_of_equinum (eq_trans (eq_symm x) c)) (sym_bound
      (eq_trans (eq_symm x) c)),le_antisymm (small_of_equinum (eq_trans (eq_symm y) l))
      (sym_bound (eq_trans (eq_symm y) l))⟩
  · rintro ⟨x,y⟩
    obtain ⟨A,u⟩ := M.cartesian q.num r.den
    obtain ⟨B,v⟩ := M.cartesian r.num q.den
    obtain ⟨T,e⟩ := mk_tags M A B
    obtain ⟨D,d⟩ := M.cartesian q.den r.den
    refine ⟨A,B,T,D,u,v,e,d,?_,?_⟩
    · change M.Equinum T s.topN.val
      rw [x]; exact count_tags (count_product u) (count_product v) e
    · change M.Equinum D s.botN.val
      rw [y]; exact count_product d
end Radius
end IU16410
