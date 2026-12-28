import IU13BNativeNORPrefixInclusion
import IU13BNativeFrozenNORProjection

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

namespace IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge

variable {M : ZFCModel.{0}} {A I z B D L K x F : M.obj}

def LocalSupport (M : ZFCModel.{0}) (N A L K I z B D x : M.obj)
    (sign : Bool) (p s : M.obj) :=
  ∃ n u, p = M.ordered n u ∧ M.sub u n ∧ M.Map s n N ∧
    NORPrefix M N A L K I z B D n u s ∧ SignedPrefix M I z x s sign

/-- Actual ground set of all locally consistent NOR prefix pairs,
indexed by original internal ordinal lengths. No test is defined
by extending a prefix to a full certificate. -/
theorem local_support_table (word : words M F) (sign : Bool) :
    ∃ U T, M.Product M.omega (M.power M.omega) U ∧
      M.Rel U F T (LocalSupport M M.omega A L K I z B D x sign) ∧
      ∀ n u s, M.mem n M.omega → M.sub u n → M.Map s n M.omega →
        (M.atPair T (M.ordered n u) s ↔
          NORPrefix M M.omega A L K I z B D n u s ∧ SignedPrefix M I z x s sign) := by
  obtain ⟨U,pu⟩ := M.cartesian M.omega (M.power M.omega)
  have signD : ∀ i z x s : Nat, M.D (fun t => SignedPrefix M (t i) (t z) (t x) (t s) sign) := by
    intro i z x s
    cases sign <;> simp only [SignedPrefix, Bool.false_eq_true, ↓reduceIte] <;> unfold Read <;> int16410
  obtain ⟨T,r⟩ := M.relate U F
    (push M.omega (push A (push L (push K (push I (push z (push B (push D (M.env x)))))))))
    (fun t => LocalSupport M (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) (t 8) (t 9) (t 10)
      sign (t 0) (t 1))
    (by unfold LocalSupport
        apply ZFCModel.D.some
        apply ZFCModel.D.some
        apply ZFCModel.D.both
        · apply ZFCModel.D.orderedEq
        apply ZFCModel.D.both
        · apply ZFCModel.D.sub
        apply ZFCModel.D.both
        · sets16410
        apply ZFCModel.D.both
        · unfold NORPrefix PrefixClear PrefixRejects Read
          int16410
        · apply signD)
  change M.Rel U F T (LocalSupport M M.omega A L K I z B D x sign) at r
  refine ⟨U,T,pu,r,?_⟩
  intro n u s nw un sm
  have uw : M.mem u (M.power M.omega) :=
    (M.laws.power_spec _ _).mpr (fun _ i => M.omega_ord.1 _ nw _ (un _ i))
  rw [r.2 _ _ ((pu _).mpr ⟨n,u,nw,uw,rfl⟩) ((word _).mpr ⟨n,nw,sm⟩)]
  constructor
  · rintro ⟨n',u',e,_,_,o,b⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact ⟨o,b⟩
  · rintro ⟨o,b⟩
    exact ⟨n,u,rfl,un,sm,o,b⟩

variable {n u s U T t b : M.obj}

/-- The original coded support table, with its unchanged exact
membership graph, reads the very same raw local conditions in the
receiving model on each old internal finite prefix. -/
theorem old_support_table_read {E : ZFCModel.{0}} (e : Inclusion M E)
    (c : Codebook M A I z B D) (sign : Bool)
    (table : ∀ n u s, M.mem n M.omega → M.sub u n → M.Map s n M.omega →
      (M.atPair T (M.ordered n u) s ↔
        NORPrefix M M.omega A L K I z B D n u s ∧ SignedPrefix M I z x s sign))
    (nw : M.mem n M.omega) (un : M.sub u n) (sm : M.Map s n M.omega) :
    E.atPair (e.j T) (E.ordered (e.j n) (e.j u)) (e.j s) ↔
      (NORPrefix E E.omega (e.j A) (e.j L) (e.j K) (e.j I) (e.j z) (e.j B) (e.j D)
        (e.j n) (e.j u) (e.j s) ∧ SignedPrefix E (e.j I) (e.j z) (e.j x) (e.j s) sign) := by
  rw [←e.ordered,e.graph,table _ _ _ nw un sm,
    nor_prefix_old_iff e c sm,signed_prefix_old_iff e c sm]

/-- The closed frozen predicate is exactly the existence of no raw
prefix conflict at any model-natural length, checked against ONE
original coded support table. -/
theorem support_table_branch
    (book : Codebook M A I z B D) (root : M.mem x A) (sign : Bool)
    (tr : real M t) (bm : M.Map b M.omega M.omega)
    (table : ∀ n u s, M.mem n M.omega → M.sub u n → M.Map s n M.omega →
      (M.atPair T (M.ordered n u) s ↔
        NORPrefix M M.omega A L K I z B D n u s ∧ SignedPrefix M I z x s sign)) :
    FrozenTest M A I z B D L K x sign t b ↔
      ∀ n, M.mem n M.omega → ∃ u s, M.sub u n ∧ same M n t u ∧
        M.Map s n M.omega ∧ M.sub s b ∧ M.atPair T (M.ordered n u) s := by
  constructor
  · rintro ⟨valid,read⟩ n nn
    obtain ⟨u,s,un,tu,sm,sb⟩ := original_prefix_exists (t := t) bm nn
    have v := valid_prefix book bm tr un tu sb valid
    have sr : SignedPrefix M I z x s sign := by
      intro value p
      have same := (read_at book bm root).mp (prefixRead_mono sb p)
      cases sign
      · exact fun eq => read ((read_at book bm root).mpr (same.trans eq))
      · exact same.symm.trans ((read_at book bm root).mp read)
    exact ⟨u,s,un,tu,sm,sb,(table _ _ _ nn un sm).mpr ⟨v,sr⟩⟩
  · intro p
    have uniq (n : M.obj) (nw : M.mem n M.omega) (u s : M.obj)
        (un : M.sub u n) (tu : same M n t u) (sm : M.Map s n M.omega) (sb : M.sub s b) :
        M.atPair T (M.ordered n u) s := by
      obtain ⟨v,r,vn,tv,rm,rb,good⟩ := p n nw
      have uv : u = v := M.laws.ext _ _ (fun i =>
        ⟨fun iu => (tv _ (un _ iu)).mp ((tu _ (un _ iu)).mpr iu),
          fun iv => (tu _ (vn _ iv)).mp ((tv _ (vn _ iv)).mpr iv)⟩)
      have sr : s = r := by
        apply map_eq sm rm
        intro i h
        exact (map_at bm (sb _ (sm.2 _ h).2)).symm.trans (map_at bm (rb _ (rm.2 _ h).2))
      rw [uv,sr]
      exact good
    have valid := valid_of_all_prefixes book bm tr (fun n nw u s un tu sm sb =>
      ((table _ _ _ nw un sm).mp (uniq _ nw _ _ un tu sm sb)).1)
    let j := M.app I x
    have jw := (book.idx.2 _ root).1
    have nw := M.laws.infinity.1.2 _ jw
    obtain ⟨u,s,un,tu,sm,sb,good⟩ := p (M.succ j) nw
    have check := ((table _ _ _ nw un sm).mp good).2
    have read (k : M.obj) : Read M I s x k ↔ Read M I b x k :=
      prefixRead_at book sm sb bm root ((M.mem_succ _ _).mpr (.inr rfl))
    refine ⟨valid,?_⟩
    cases sign
    · intro yes
      exact check z ((read _).mpr yes) rfl
    · have source : Read M I b x (M.app b (M.app I x)) :=
        (read_at book bm root).mpr rfl
      exact (read_at book bm root).mpr (check _ ((read _).mpr source))

end IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
