import IU225NativePairLowers
import IU225Endpoint

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU225.OrbitPairTest
open IU225 IU225.AEToFull
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000

/-- A test on the whole degree object, independent of the representative. -/
def Under (x : Real M) (d : M.obj) : Prop :=
  ∃ y : Real M, d = degree y ∧ TLe x y

theorem under_degree (x y : Real M) : Under x (degree y) ↔ TLe x y :=
  ⟨fun ⟨_,e,h⟩ => h.trans (sameDegree e.symm),fun h => ⟨y,rfl,h⟩⟩

theorem underD {Γ : Type u} {C : Ctx M Γ} {x : Γ → Real M} {d : Γ → M.obj}
    (hx : RV C x) (hd : V C d) : D C (fun t => Under (x t) (d t)) := by
  apply D.exR
  let y := RV.view (V.last C)
  exact (hd.up.eq (V.degree y)).and (D.TLe hx.up y)

/-- Independent target entries are distinct and have no common lower
    outside the two bases, on the actual degree objects. -/
def GoodPair (B : ListCode M) (j k : N M) (a b : M.obj) : Prop :=
  a ≠ b ∧ ∀ x : Real M, Under x a → Under x b →
    TLe x (B.baseAt (lo j)) ∧ TLe x (B.baseAt (lo k))

theorem goodPairD {Γ : Type u} {C : Ctx M Γ} (B : ListCode M)
    {j k : Γ → N M} {a b : Γ → M.obj}
    (hj : Num C j) (hk : Num C k) (ha : V C a) (hb : V C b) :
    D C (fun t => GoodPair B (j t) (k t) (a t) (b t)) := by
  apply D.and (ha.eq hb).neg
  apply D.allR
  let x := RV.view (V.last C)
  exact (underD x ha.up).imp ((underD x hb.up).imp
    ((D.TLe x (RV.view ((V.const B.bases).rd hj.up.lo.v))).and
      (D.TLe x (RV.view ((V.const B.bases).rd hk.up.lo.v)))))

/-- The actual all-pairs target test, including in-model countable rosters. -/
def PairTest (B : ListCode M) (b : M.obj) :=
  ∀ j k : N M, B.Pos j → B.Pos k → j ≠ k → GoodPair B j k (get b j) (get b k)

theorem pairTestD {Γ : Type u} {C : Ctx M Γ} (B : ListCode M)
    {b : Γ → M.obj} (hb : V C b) : D C (fun t => PairTest B (b t)) := by
  unfold PairTest
  apply D.allN
  apply D.allN
  let j := (Num.norm (V.last C)).up
  let k := Num.norm (V.last C.up)
  exact (posD B j).imp ((posD B k).imp
    ((j.v.eq k.v).neg.congr (fun _ => not_congr ⟨N.ext,congrArg N.v⟩)
      |>.imp (goodPairD B j k (getV hb.up.up j) (getV hb.up.up k))))

theorem pairTest_align (B : ListCode M) {a b : M.obj} (h : Align B a b) :
    PairTest B a ↔ PairTest B b := by
  have one (a b : M.obj) (h : Align B a b) (p : PairTest B b) : PairTest B a := by
    obtain ⟨g,u,e⟩ := h
    intro j k hj hk ne
    have q := p (g j) (g k) (u.maps _ hj) (u.maps _ hk) (fun w => ne (u.inj _ _ hj hk w))
    unfold GoodPair at q ⊢
    simpa only [← e _ hj,← e _ hk,u.same _ hj,u.same _ hk] using q
  exact ⟨one b a h.symm,one a b h⟩

def physicalDegree (B : ListCode M) (r i : M.obj) : M.obj :=
  degree (IU222FO.X M (nativeBases B) r i)

theorem physicalDegreeV {Γ : Type u} {C : Ctx M Γ} (B : ListCode M)
    {r i : Γ → M.obj} (hr : V C r) (hi : V C i) :
    V C (fun t => physicalDegree B (r t) (i t)) :=
  V.degree ((RV.view ((V.const (nativeBases B)).rd hi)).join (RV.view (hr.rd hi)))

theorem native_physicalDegree (B : ListCode M) (r : Real M) {i : N M} (h : B.Pos i) :
    physicalDegree B (IU221FO.sample (nativeSites B) (nativeNumbering B) r) i.v =
      sample B r i := by
  unfold physicalDegree IU222FO.X sample
  rw [native_base_read B i h,
    sampled_native_row (native_site_mem B i h) (native_serial B i h)]

def PhysicalPair (B : ListCode M) (i j r : M.obj) : Prop :=
  i ≠ j → GoodPair B (asN M i) (asN M j) (physicalDegree B r i) (physicalDegree B r j)

theorem physicalPairD {Γ : Type u} {C : Ctx M Γ} (B : ListCode M)
    {i j r : Γ → M.obj} (hi : V C i) (hj : V C j) (hr : V C r) :
    D C (fun t => PhysicalPair B (i t) (j t) (r t)) :=
  (hi.eq hj).neg.imp (goodPairD B (Num.norm hi) (Num.norm hj) (physicalDegreeV B hr hi)
    (physicalDegreeV B hr hj))

theorem physical_pairs (B : ListCode M) (ad : AD M) :
    IU222FO.Typical M (nativeSites B) (fun r => ∀ i, M.mem i (nativeSites B) →
      ∀ j, M.mem j (nativeSites B) → PhysicalPair B i j r) := by
  have c : IU222FO.CountableIn M (nativeSites B) := ⟨nativeNumbering B,native_numbered B⟩
  let f := IU222FO.fair_facts_of_ad M ad
  apply f.simultaneous c c
  · exact D.all ((V.last (base M).up).mem (V.const (nativeSites B)) |>.imp
      (physicalPairD B (V.root M).up.up (V.last (base M).up) (V.last (base M)).up))
  intro i hi
  apply f.simultaneous c c
  · exact physicalPairD B (V.const i) (V.root M).up (V.last (base M))
  intro j hj
  by_cases e : i = j
  · exact IU222FO.typical_all (fun _ _ h => (h e).elim)
  have bi : B.Pos (asN M i) := ((native_sites_spec B i).mp hi).2
  have bj : B.Pos (asN M j) := ((native_sites_spec B j).mp hj).2
  have ri (x : M.obj) (hx : M.mem x (nativeSites B)) : (asN M x).v = x :=
    congrArg N.v (asN_v (⟨x,((native_sites_spec B x).mp hx).1⟩ : N M))
  refine (Joined224.independent_lowers ad c (nativeBases B) hi hj e).imp ?_
  intro r _ q _
  unfold GoodPair physicalDegree
  refine ⟨q.1,fun x h k => ?_⟩
  have z := q.2 x ((under_degree _ _).mp h) ((under_degree _ _).mp k)
  have ei := native_base_read B (asN M i) bi
  have ej := native_base_read B (asN M j) bj
  rw [ri i hi] at ei
  rw [ri j hj] at ej
  rwa [ei,ej] at z

theorem ordered_pair_test (B : ListCode M) (ad : AD M) :
    Full (fun r => ∀ b, Draw B r b → PairTest B b) := by
  let P := fun r => ∀ i, M.mem i (nativeSites B) →
    ∀ j, M.mem j (nativeSites B) → PhysicalPair B i j r
  have d : D (base M) P := by
    unfold P
    apply D.all; apply D.imp ((V.last (base M)).mem (V.const _))
    apply D.all; apply D.imp ((V.last (base M).up).mem (V.const _))
    exact physicalPairD B (V.last (base M)).up (V.last (base M).up) (V.root M).up.up
  refine (numbered_typical_to_full ad (native_numbered B)
    (IU222FO.Dyadic.sample_region (nativeSites B) (nativeNumbering B) d) (physical_pairs B ad)).mono ?_
  intro r q b h j k hj hk e
  have t := q j.v (native_site_mem B j hj) k.v (native_site_mem B k hk)
    (fun w => e (N.ext w))
  rw [asN_v,asN_v,native_physicalDegree B r hj,native_physicalDegree B r hk,
    ← h.2 _ hj,← h.2 _ hk] at t
  exact t

/-- Encode a pointwise invariant test once on the original orbit carrier.
    The inverse direction is proved using an actual normalized member. -/
theorem orbit_test (B : ListCode M) {P : M.obj → Prop} (p : D (base M) P)
    (inv : ∀ {a b}, Align B a b → (P a ↔ P b)) :
    ∃ E, ∀ b, Rows B b → (M.mem (orbitOf B b) E ↔ P b) := by
  obtain ⟨E,e⟩ := sep (M.power (arraySpace M)) (p := fun o => ∀ b, M.mem b o → P b)
    (D.all (((V.last (base M)).mem (V.root M).up).imp ((p.pull (by intro f h; rcases h with (rfl|⟨c,rfl⟩); exact Or.inl rfl; exact (base M).up.param c)))))
  refine ⟨E,fun b hb => ?_⟩
  rw [e,and_iff_right (orbitMem B b)]
  constructor
  · intro h
    obtain ⟨c,hc,k⟩ := normalize B b
    have a : Align B b c := ⟨id,perm_id B,fun i hi => (k i hi).symm⟩
    exact (inv a).mpr (h _ ((orbit_spec B b c).mpr ⟨bounded hc (a.symm.rows hb),hc,a⟩))
  · intro h c hc
    exact (inv ((orbit_spec B b c).mp hc).2.2).mp h

/-- Pushes transports the genuine pair test to every labeling of the
    output orbit, with no chosen section or output order. -/
theorem pushed_pair_test {A B : ListCode M} {F : M.obj} (ad : AD M)
    (push : Pushes A B F) :
    Full (fun r => ∀ a, Draw A r a → ∀ b, Rows B b →
      read M F (orbitOf A a) = orbitOf B b → PairTest B b) := by
  obtain ⟨E,h⟩ := orbit_test B (pairTestD B (V.root M)) (pairTest_align B)
  have q : Full (Event B E) :=
    (ordered_pair_test B ad).mono fun r v b hb => (h b hb.rows).mpr (v b hb)
  exact ((push E).mpr q).mono fun r v a ha b hb e =>
    (h b hb).mp (e ▸ v a ha)

end IU225.OrbitPairTest
