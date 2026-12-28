import RelayShortPreExtenderCarrierNative
import RelayFiniteFactorCopyRostersNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets

variable {M : ZFCModel.{0}}

/-- One actual E table on every source subset in the bounded domain,
cutting the image at the original issuing support. No pre-existing
extender or outcome graph is assumed. -/
theorem actual_derived_extender_table {X Y j D Λ : M.obj}
    (el : Elementary M X Y j) (tx : M.isTrans X) (d : M.mem (M.power D) X) :
    ∃ E, M.Map E (M.power D) (M.power Λ) ∧
      ∀ A x, M.sub A D → (M.mem x (M.app E A) ↔ M.mem x Λ ∧ M.mem x (M.app j A)) := by
  obtain ⟨E,er⟩ := M.relate (M.power D) (M.power Λ) (push j (M.env Λ))
    (fun s => ∃ B, M.atPair (s 2) (s 0) B ∧
      ∀ x, M.mem x (s 1) ↔ M.mem x (s 3) ∧ M.mem x B) (by sets16410)
  change M.Rel (M.power D) (M.power Λ) E (fun A C => ∃ B, M.atPair j A B ∧
    ∀ x, M.mem x C ↔ M.mem x Λ ∧ M.mem x B) at er
  obtain ⟨em,ee⟩ := er.map (by
    intro A ad
    have ax := tx _ d _ ad
    obtain ⟨C,cc⟩ := M.cut Λ (M.env (M.app j A)) (fun s => M.mem (s 0) (s 1)) (by sets16410)
    change ∀ x, M.mem x C ↔ M.mem x Λ ∧ M.mem x (M.app j A) at cc
    refine ⟨C,(M.laws.power_spec _ _).mpr (fun x hx => ((cc _).mp hx).1),
      ⟨_,(el.1.2 _ ax).2,cc⟩,?_⟩
    rintro T _ ⟨B,ab,bb⟩
    rw [← map_at el.1 ab] at bb
    exact M.laws.ext _ _ (fun x => (bb x).trans (cc x).symm))
  refine ⟨E,em,?_⟩
  intro A x ad
  obtain ⟨B,ab,bb⟩ := ee _ ((M.laws.power_spec _ _).mpr ad)
  rw [← map_at el.1 ab] at bb
  exact bb x

def BinaryTestIn (M : ZFCModel.{0}) (X f g S : M.obj) (b : Bool) :=
  ∀ z, M.mem z X → (M.mem z S ↔
    ∃ i, M.mem i X ∧ ∃ k, M.mem k X ∧ ∃ u, M.mem u X ∧ ∃ v, M.mem v X ∧
      graphIn M X f i u ∧ graphIn M X g k v ∧ OrderedIn M X z i k ∧ testAt M b u v)

theorem binary_test_in_adm (M : ZFCModel.{0}) (b : Bool) :
    Emb.Adm M (fun X s => BinaryTestIn M X (s 0) (s 1) (s 2) b) := by
  have f := graphIn_adm M 0 4 6 (by decide) (by decide) (by decide)
  have g := graphIn_adm M 1 5 7 (by decide) (by decide) (by decide)
  have o := ordered_test M 3 4 5 (by decide) (by decide) (by decide)
  cases b
  · refine (((Emb.member M 3 2).iff ((f.and (g.and (o.and (Emb.member M 6 7)))).some 7 |>.some 6 |>.some 5 |>.some 4)).all 3).congr ?_
    intro X s
    simp (disch := decide) only [BinaryTestIn,testAt, Bool.false_eq_true,ite_false,Function.update_self,Function.update_of_ne]
  · refine (((Emb.member M 3 2).iff ((f.and (g.and (o.and (Emb.equal M 6 7)))).some 7 |>.some 6 |>.some 5 |>.some 4)).all 3).congr ?_
    intro X s
    simp (disch := decide) only [BinaryTestIn,testAt,ite_true,Function.update_self,Function.update_of_ne]

private theorem pair_arguments_in {X p i u : M.obj} (t : M.isTrans X)
    (px : M.mem p X) (r : M.atPair p i u) : M.mem i X ∧ M.mem u X := by
  have p' := t _ px _ r
  have I := t _ p' (M.pair i u) ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact ⟨t _ I _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),
    t _ I _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

theorem binary_test_in_iff {X f g S : M.obj} {b : Bool} (t : M.isTrans X)
    (fx : M.mem f X) (gx : M.mem g X) (sx : M.mem S X)
    (pairing : ∀ i k, M.mem i X → M.mem k X → M.mem (M.ordered i k) X) :
    BinaryTestIn M X f g S b ↔ ShortBinaryTest M f g S b := by
  have localIff z (zx : M.mem z X) :
      (∃ i, M.mem i X ∧ ∃ k, M.mem k X ∧ ∃ u, M.mem u X ∧ ∃ v, M.mem v X ∧
      graphIn M X f i u ∧ graphIn M X g k v ∧ OrderedIn M X z i k ∧ testAt M b u v) ↔
      (∃ i k u v, M.atPair f i u ∧ M.atPair g k v ∧ z = M.ordered i k ∧ testAt M b u v) := by
    constructor
    · rintro ⟨i,ix,k,kx,u,ux,v,vx,r,s,e,bv⟩
      exact ⟨i,k,u,v,(graphIn_iff t fx ix ux).mp r,(graphIn_iff t gx kx vx).mp s,
        (ordered_in_iff t zx ix kx).mp e,bv⟩
    · rintro ⟨i,k,u,v,r,s,e,bv⟩
      obtain ⟨ix,ux⟩ := pair_arguments_in t fx r
      obtain ⟨kx,vx⟩ := pair_arguments_in t gx s
      exact ⟨i,ix,k,kx,u,ux,v,vx,(graphIn_iff t fx ix ux).mpr r,
        (graphIn_iff t gx kx vx).mpr s,(ordered_in_iff t zx ix kx).mpr e,bv⟩
  refine ⟨?_,fun h z zx => (h z).trans (localIff z zx).symm⟩
  intro h z
  constructor
  · intro m
    have zx := t _ sx _ m
    exact (localIff _ zx).mp ((h _ zx).mp m)
  · intro r
    obtain ⟨i,k,u,v,a,b',e,tst⟩ := r
    obtain ⟨ix,_⟩ := pair_arguments_in t fx a
    obtain ⟨kx,_⟩ := pair_arguments_in t gx b'
    have zx := e.symm ▸ pairing i k ix kx
    exact (h _ zx).mpr ((localIff _ zx).mpr ⟨i,k,u,v,a,b',e,tst⟩)

theorem elementary_copies_binary_test {X Y j f g S : M.obj} {b : Bool}
    (e : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (fx : M.mem f X) (gx : M.mem g X) (sx : M.mem S X)
    (xp : ∀ i k, M.mem i X → M.mem k X → M.mem (M.ordered i k) X)
    (yp : ∀ i k, M.mem i Y → M.mem k Y → M.mem (M.ordered i k) Y)
    (r : ShortBinaryTest M f g S b) :
    ShortBinaryTest M (M.app j f) (M.app j g) (M.app j S) b :=
  (binary_test_in_iff ty (e.1.2 _ fx).1 (e.1.2 _ gx).1 (e.1.2 _ sx).1 yp).mp
    ((e.transfer3 (binary_test_in_adm M b) fx gx sx).mp ((binary_test_in_iff tx fx gx sx xp).mpr r))

end IU13B2.Dyadic.InternalTree.Loom.RankSets
