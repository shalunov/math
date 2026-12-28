import SharpOriginalForcing
import Iteration16410
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {G : Set V.obj}

/-- No new internally finite assignment tuples to an old set, even
when the actual model's omega is externally nonstandard. The proof
uses a real internal induction predicate, namely membership in the
image of the old powerset of omega×U. -/
theorem sharp_old_finite_assignment (M : Presentation O) (g : Generic O G)
    {U P : V.obj} (pdef : V.Product V.omega U P)
    {n f : (extension M g).obj} (hn : (extension M g).mem n (extension M g).omega)
    (mf : (extension M g).Map f n (check M g U)) :
    ∃ F, V.sub F P ∧ check M g F = f := by
  let E := extension M g
  let j := check M g
  have om : E.omega = j V.omega := rfl
  have emp : E.empty = j V.empty := rfl
  have prop : ∀ n, E.mem n E.omega → ∀ f, E.Map f n (j U) → E.mem f (j (V.power P)) := by
    apply E.induct (push (j U) (E.env (j (V.power P))))
      (fun s => ∀ f, E.Map f (s 0) (s 1) → E.mem f (s 2))
      (by sets16410)
    · intro F mF
      have h : F = E.empty := by
        apply E.laws.ext
        intro x
        exact ⟨fun h => by
          obtain ⟨a,ha,_⟩ := mF.1 x h
          exact (E.laws.empty_spec a ha).elim,
          fun h => (E.laws.empty_spec x h).elim⟩
      rw [h,emp]
      exact (sharp_ground_membership M g _ _).mpr ((V.laws.power_spec _ _).mpr
        (fun x hx => (V.laws.empty_spec x hx).elim))
    · intro n hn ih f mf
      obtain ⟨r,rr⟩ := E.relate n (j U) (E.env f)
        (fun s => E.atPair (s 2) (s 0) (s 1)) (by int16410)
      change E.Rel n (j U) r (fun x y => E.atPair f x y) at rr
      have below (x : E.obj) (h : E.mem x n) : E.mem x (E.succ n) :=
        (E.mem_succ _ _).mpr (.inl h)
      obtain ⟨mr,rr'⟩ := rr.map (fun x hx =>
        ⟨_,(mf.2 _ (below x hx)).1,(mf.2 _ (below x hx)).2,
          fun _ _ e => (map_at mf e).symm⟩)
      obtain ⟨R,RP,Rr⟩ := ((extension_spec M g).1 _ _).mp (ih r mr)
      obtain ⟨n₀,n₀ω,n₀eq⟩ := ((extension_spec M g).1 _ _).mp (om ▸ hn)
      have top : E.mem n (E.succ n) := (E.mem_succ _ _).mpr (.inr rfl)
      obtain ⟨y₀,y₀U,y₀eq⟩ := ((extension_spec M g).1 _ _).mp (mf.2 n top).1
      let p := V.ordered n₀ y₀
      let F := V.sUnion (V.pair R (V.singleton p))
      have oldp : V.mem p P := (pdef p).mpr ⟨n₀,y₀,n₀ω,y₀U,rfl⟩
      have oldF : V.sub F P := by
        intro x h
        obtain ⟨b,hb,xb⟩ := (V.laws.union_spec _ _).mp h
        rcases (V.laws.pair_spec _ _ _).mp hb with rfl|rfl
        · exact (V.laws.power_spec _ _).mp RP x xb
        · rcases (V.laws.pair_spec _ _ _).mp xb with rfl|rfl <;> exact oldp
      have jp : j p = E.ordered n (E.app f n) := by
        exact (old_ordered M g n₀ y₀).trans (congrArg₂ E.ordered n₀eq y₀eq)
      have jf : j F = E.sUnion (E.pair r (E.singleton (j p))) := by
        change check M g (V.sUnion (V.pair R (V.singleton p))) = _
        rw [old_union,old_pair,Sets.singleton,old_pair]
        exact congrArg E.sUnion (congrArg (fun z => E.pair z (E.pair (j p) (j p))) Rr)
      have eq : f = j F := by
        apply E.laws.ext
        intro x
        rw [jf,E.laws.union_spec]
        constructor
        · intro hx
          obtain ⟨i,hi,rfl⟩ := mf.1 x hx
          rcases (E.mem_succ _ _).mp hi with lo|rfl
          · refine ⟨r,(E.laws.pair_spec _ _ _).mpr (.inl rfl),?_⟩
            exact (map_at mf (rr' i lo)) ▸ (mr.2 i lo).2
          · exact ⟨_,(E.laws.pair_spec _ _ _).mpr (.inr rfl),
              (E.laws.pair_spec _ _ _).mpr (.inl jp.symm)⟩
        · rintro ⟨z,hz,hx⟩
          rcases (E.laws.pair_spec _ _ _).mp hz with rfl|rfl
          · obtain ⟨i,hi,rfl⟩ := mr.1 _ hx
            exact rr' i hi
          · obtain u|u := (E.laws.pair_spec _ _ _).mp hx
            · exact u.symm ▸ (jp.symm ▸ (mf.2 n top).2)
            · exact u.symm ▸ (jp.symm ▸ (mf.2 n top).2)
      rw [eq]
      exact (sharp_ground_membership M g _ _).mpr ((V.laws.power_spec _ _).mpr oldF)
  obtain ⟨F,hF,e⟩ := ((extension_spec M g).1 _ _).mp (prop n hn f mf)
  exact ⟨F,(V.laws.power_spec _ _).mp hF,e⟩

end IU13B2.Dyadic.InternalTree.Loom
