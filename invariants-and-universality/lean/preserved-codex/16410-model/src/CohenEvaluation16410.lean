import Comparison16410

/-! Interpret the generic bits and arbitrary ground rosters with actual
internal graphs. No external comprehension or valuation oracle is needed. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410
universe u
open ZFCModel

theorem ZFCModel.sections (M : ZFCModel.{u}) (A B r : M.obj) :
    ∃ f, M.Map f A (M.power B) ∧ ∀ i, M.mem i A → ∀ n, M.mem n B →
      (M.mem n (M.app f i) ↔ M.atPair r i n) := by
  obtain ⟨s,hs⟩ := M.relate A (M.power B) (push B (M.env r))
    (fun z => ∀ n, M.mem n (z 2) → (M.mem n (z 1) ↔ M.atPair (z 3) (z 0) n))
    (by int16410)
  apply select hs
  intro i _
  obtain ⟨y,hy⟩ := M.cut B (push i (M.env r))
    (fun z => M.atPair (z 2) (z 1) (z 0)) (by int16410)
  exact ⟨y,(M.laws.power_spec _ _).mpr (fun x hx => ((hy x).mp hx).1),
    fun x hx => ⟨fun h => ((hy x).mp h).2,fun h => (hy x).mpr ⟨hx,h⟩⟩⟩

namespace GenericPair
variable (E : GenericPair.{u})

theorem lift_mem (x y : E.ground.obj) :
    E.extension.mem (E.includeGround x) (E.includeGround y) ↔ E.ground.mem x y := by
  rw [E.membership]
  exact ⟨fun ⟨a,h,e⟩ => (E.injective _ _ e) ▸ h, fun h => ⟨_,h,rfl⟩⟩

theorem lift_pair (x y : E.ground.obj) :
    E.includeGround (E.ground.pair x y) =
      E.extension.pair (E.includeGround x) (E.includeGround y) := by
  apply E.extension.laws.ext
  intro t
  rw [E.membership, E.extension.laws.pair_spec]
  constructor
  · rintro ⟨a,h,rfl⟩
    rcases (E.ground.laws.pair_spec _ _ _).mp h with e|e
    · exact .inl (congrArg _ e)
    · exact .inr (congrArg _ e)
  · rintro (h|h)
    · exact ⟨_,(E.ground.laws.pair_spec _ _ _).mpr (.inl rfl),h.symm⟩
    · exact ⟨_,(E.ground.laws.pair_spec _ _ _).mpr (.inr rfl),h.symm⟩

theorem lift_ordered (x y : E.ground.obj) :
    E.includeGround (E.ground.ordered x y) =
      E.extension.ordered (E.includeGround x) (E.includeGround y) := by
  unfold Sets.ordered Sets.singleton
  rw [E.lift_pair,E.lift_pair,E.lift_pair]

theorem lift_atPair (r i x : E.ground.obj) :
    E.extension.atPair (E.includeGround r) (E.includeGround i) (E.includeGround x) ↔
      E.ground.atPair r i x := by
  unfold Sets.atPair
  rw [← E.lift_ordered,E.lift_mem]

theorem lift_unique {r a b i : E.ground.obj} (hr : E.ground.Map r a b)
    {y : E.extension.obj} (hy : E.extension.atPair (E.includeGround r) (E.includeGround i) y) :
    E.includeGround (E.ground.app r i) = y := by
  obtain ⟨t,ht,e⟩ := (E.membership _ _).mp hy
  obtain ⟨x,_,eq⟩ := hr.1 _ ht
  rw [eq,E.lift_ordered] at e
  obtain ⟨e1,e2⟩ := ordered_inj (M := E.extension) e
  rw [← E.injective _ _ e1]
  exact e2

theorem lift_K (pr : E.Preserves) {i : E.ground.obj} (hi : E.ground.mem i E.ground.K) :
    E.extension.mem (E.includeGround i) E.extension.K :=
  pr.K ▸ (E.lift_mem _ _).mpr hi

theorem lift_nat (pr : E.Preserves) {n : E.ground.obj} (hn : E.ground.mem n E.ground.omega) :
    E.extension.mem (E.includeGround n) E.extension.omega :=
  pr.omega ▸ (E.lift_mem _ _).mpr hn

theorem build_columns (pr : E.Preserves) : ∃ r, E.ColumnGraph r := by
  let N := E.extension
  obtain ⟨d,hd⟩ := N.relate N.K N.omega (push E.generic (N.env (E.includeGround E.ground.one)))
    (fun s => ∃ p u, N.mem p (s 2) ∧ u = N.ordered (s 0) (s 1) ∧ N.atPair p u (s 3))
    (by int16410)
  obtain ⟨r,hr,h⟩ := N.sections N.K N.omega d
  refine ⟨r,hr,?_⟩
  intro i hi n hn
  have a := E.lift_K pr hi
  have b := E.lift_nat pr hn
  refine (h _ a _ b).trans ((hd.2 _ _ a b).trans ?_)
  constructor
  · rintro ⟨p,u,hp,hu,he⟩
    obtain ⟨q,_,rfl⟩ := E.conditions _ hp
    refine ⟨q,hp,(E.lift_atPair _ _ _).mp ?_⟩
    rw [E.lift_ordered]
    subst u
    exact he
  · rintro ⟨p,hp,he⟩
    exact ⟨_,_,hp,(E.lift_ordered i n),(E.lift_atPair _ _ _).mpr he⟩

theorem build_evaluation (pr : E.Preserves) (f : E.ground.obj) (hf : E.Roster f) :
    ∃ d, E.extension.Map d E.extension.K (E.extension.power E.extension.omega) ∧
      ∀ i, E.ground.mem i E.ground.K →
        E.Reads (E.ground.app f i) (E.extension.app d (E.includeGround i)) := by
  let N := E.extension
  obtain ⟨r,hr⟩ := N.relate N.K N.omega (push (E.includeGround f) (N.env E.generic))
    (fun s => ∃ t a p, N.atPair (s 2) (s 0) t ∧ N.atPair t (s 1) a ∧
      N.mem p a ∧ N.mem p (s 3)) (by int16410)
  obtain ⟨d,hd,h⟩ := N.sections N.K N.omega r
  obtain ⟨T,hT,F,_⟩ := hf
  refine ⟨d,hd,?_⟩
  intro i hi n hn
  obtain ⟨_,ht,_⟩ := (hT _).mp (F.2 i hi).1
  have a := E.lift_K pr hi
  have b := E.lift_nat pr hn
  refine (h _ a _ b).trans ((hr.2 _ _ a b).trans ?_)
  constructor
  · rintro ⟨t,u,p,ht',hu,hp,hg⟩
    have et := E.lift_unique F ht'
    subst t
    have eu := E.lift_unique ht hu
    subst u
    obtain ⟨q,hq,rfl⟩ := (E.membership _ _).mp hp
    exact ⟨q,hq,hg⟩
  · rintro ⟨p,hp,hg⟩
    exact ⟨_,_,_,(E.lift_atPair _ _ _).mpr (F.2 i hi).2,
      (E.lift_atPair _ _ _).mpr (ht.2 n hn).2,(E.lift_mem _ _).mpr hp,hg⟩

end GenericPair
end IU16410
