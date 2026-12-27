import IU225OrbitPairTest

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU225.OrbitPairTest
open IU225 IU225.AEToFull
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000

/-- The printed restriction on source bases: whenever a target entry
    computes a source base, its own base already computes it. -/
def BaseTest (A B : ListCode M) (b : M.obj) :=
  ∀ i j : N M, A.Pos i → B.Pos j → Under (A.baseAt (lo i)) (get b j) →
    Legal A B (lo i) (lo j)

theorem baseAtV {Γ : Type u} {C : Ctx M Γ} (A : ListCode M) {i : Γ → N M}
    (hi : Num C i) : RV C (fun t => A.baseAt (lo (i t))) :=
  RV.view ((V.const A.bases).rd hi.lo.v)

theorem baseTestD {Γ : Type u} {C : Ctx M Γ} (A B : ListCode M)
    {b : Γ → M.obj} (hb : V C b) : D C (fun t => BaseTest A B (b t)) := by
  unfold BaseTest Legal
  apply D.allN
  apply D.allN
  let i := (Num.norm (V.last C)).up
  let j := Num.norm (V.last C.up)
  exact (posD A i).imp ((posD B j).imp
    ((underD (baseAtV A i) (getV hb.up.up j)).imp (D.TLe (baseAtV A i) (baseAtV B j))))

theorem baseTest_align (A B : ListCode M) {a b : M.obj} (h : Align B a b) :
    BaseTest A B a ↔ BaseTest A B b := by
  have one (a b : M.obj) (h : Align B a b) (p : BaseTest A B b) : BaseTest A B a := by
    obtain ⟨g,u,e⟩ := h
    intro i j hi hj w
    have z := p i (g j) hi (u.maps _ hj) (e _ hj ▸ w)
    rwa [u.same j hj] at z
  exact ⟨one b a h.symm,one a b h⟩

def PhysicalBase (A B : ListCode M) (i j r : M.obj) : Prop :=
  Under (A.baseAt (lo (asN M i))) (physicalDegree B r j) →
    Legal A B (lo (asN M i)) (lo (asN M j))

theorem physicalBaseD {Γ : Type u} {C : Ctx M Γ} (A B : ListCode M)
    {i j r : Γ → M.obj} (hi : V C i) (hj : V C j) (hr : V C r) :
    D C (fun t => PhysicalBase A B (i t) (j t) (r t)) :=
  (underD (baseAtV A (Num.norm hi)) (physicalDegreeV B hr hj)).imp
    (D.TLe (baseAtV A (Num.norm hi)) (baseAtV B (Num.norm hj)))

theorem native_base_obj (B : ListCode M) {j : M.obj} (hj : M.mem j (nativeSites B)) :
    IU222FO.row M (nativeBases B) j = B.baseAt (lo (asN M j)) := by
  have h := (native_sites_spec B j).mp hj
  have e : (asN M j).v = j := congrArg N.v (asN_v (⟨j,h.1⟩ : N M))
  have q := native_base_read B (asN M j) h.2
  rwa [e] at q

theorem physical_base_at (A B : ListCode M) (ad : AD M) (i j : M.obj)
    (hj : M.mem j (nativeSites B)) :
    IU222FO.Typical M (nativeSites B) (PhysicalBase A B i j) := by
  let x := A.baseAt (lo (asN M i))
  let t := nativeBases B
  have z : Joined224.ZeroOne M := IU222FO.zero_one_of_ad M ad
  have h := Joined224.forces z t j x
  have sub : M.sub (IU222FO.single M j) (nativeSites B) :=
    fun k hk => (IU222FO.single_mem.mp hk).symm ▸ hj
  have q : IU222FO.Typical M (nativeSites B) (fun r =>
      TLe x (IU222FO.X M t (IU222FO.restrict M (IU222FO.single M j) r) j) →
      Joined224.Common M t j x) := IU222FO.pull_null sub h
  refine q.imp fun r _ v w => ?_
  have e : IU222FO.X M t (IU222FO.restrict M (IU222FO.single M j) r) j =
      IU222FO.X M t r j := by
    unfold IU222FO.X
    rw [IU222FO.restrict_at (IU222FO.single_mem.mpr rfl)]
  have c := Joined224.legal_of_common ad z (v (e.symm ▸ (under_degree _ _).mp w))
  unfold Legal
  rwa [show IU222FO.row M t j = _ from native_base_obj B hj] at c

theorem physical_bases (A B : ListCode M) (ad : AD M) :
    IU222FO.Typical M (nativeSites B) (fun r => ∀ i, M.mem i (nativeSites A) →
      ∀ j, M.mem j (nativeSites B) → PhysicalBase A B i j r) := by
  let ca : IU222FO.CountableIn M (nativeSites A) := ⟨nativeNumbering A,native_numbered A⟩
  let cb : IU222FO.CountableIn M (nativeSites B) := ⟨nativeNumbering B,native_numbered B⟩
  let f := IU222FO.fair_facts_of_ad M ad
  apply f.simultaneous cb ca
  · exact D.all ((V.last (base M).up).mem (V.const (nativeSites B)) |>.imp
      (physicalBaseD A B (V.root M).up.up (V.last (base M).up) (V.last (base M)).up))
  intro i _
  apply f.simultaneous cb cb
  · exact physicalBaseD A B (V.const i) (V.root M).up (V.last (base M))
  exact physical_base_at A B ad i

/-- Both independent target conclusions hold together, under the
    actual internal product on all target blocks. -/
theorem ordered_pair_base_test (A B : ListCode M) (ad : AD M) :
    Full (fun r => ∀ b, Draw B r b → PairTest B b ∧ BaseTest A B b) := by
  let P := fun r => ∀ i, M.mem i (nativeSites B) →
    ∀ j, M.mem j (nativeSites B) → PhysicalPair B i j r
  let Q := fun r => ∀ i, M.mem i (nativeSites A) →
    ∀ j, M.mem j (nativeSites B) → PhysicalBase A B i j r
  have p : D (base M) P := by
    unfold P
    apply D.all; apply D.imp ((V.last (base M)).mem (V.const _))
    apply D.all; apply D.imp ((V.last (base M).up).mem (V.const _))
    exact physicalPairD B (V.last (base M)).up (V.last (base M).up) (V.root M).up.up
  have d : D (base M) Q := by
    unfold Q
    apply D.all; apply D.imp ((V.last (base M)).mem (V.const _))
    apply D.all; apply D.imp ((V.last (base M).up).mem (V.const _))
    exact physicalBaseD A B (V.last (base M)).up (V.last (base M).up) (V.root M).up.up
  refine (numbered_typical_to_full ad (native_numbered B)
    (IU222FO.Dyadic.sample_region (nativeSites B) (nativeNumbering B) (p.and d))
    (IU222FO.typical_pair (physical_pairs B ad) (physical_bases A B ad))).mono ?_
  intro r ⟨h,k⟩ b w
  constructor
  · intro i j hi hj hij
    have t := h i.v (native_site_mem B i hi) j.v (native_site_mem B j hj)
      (fun v => hij (N.ext v))
    rw [asN_v,asN_v,native_physicalDegree B r hi,native_physicalDegree B r hj,
      ← w.2 _ hi,← w.2 _ hj] at t
    exact t
  · intro i j hi hj
    have t := k i.v (native_site_mem A i hi) j.v (native_site_mem B j hj)
    unfold PhysicalBase at t
    rwa [asN_v,asN_v,native_physicalDegree B r hj,← w.2 _ hj] at t

/-- Pull both target tests to the actual source tape. The true Arrow
    supplies an output representative, and every representative satisfies
    the two tests simultaneously. -/
theorem pushed_pair_base_test {A B : ListCode M} {F : M.obj} (ad : AD M)
    (arrow : Arrow A B F) (push : Pushes A B F) :
    Full (fun r => ∀ a, Draw A r a →
      (∃ b, Rows B b ∧ read M F (orbitOf A a) = orbitOf B b) ∧
      ∀ b, Rows B b → read M F (orbitOf A a) = orbitOf B b → PairTest B b ∧ BaseTest A B b) := by
  obtain ⟨E,h⟩ := orbit_test B ((pairTestD B (V.root M)).and (baseTestD A B (V.root M)))
    (fun v => and_congr (pairTest_align B v) (baseTest_align A B v))
  have q : Full (Event B E) :=
    (ordered_pair_base_test A B ad).mono fun _ v b hb => (h b hb.rows).mpr (v b hb)
  exact ((push E).mpr q).mono fun _ v a ha =>
    ⟨arrow.typed _ ha.rows,fun b hb e => (h b hb).mp (e ▸ v a ha)⟩

end IU225.OrbitPairTest
