import IU225FullBoth
import IU225OrbitBaseTest

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU225.OrbitPairTest
open IU225 IU225.AEToFull
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 7700000
set_option maxRecDepth 6000

def Bounded (d : M.obj) (b : Real M) :=
  ∃ x : Real M, d = degree x ∧ TLe x b

theorem bounded_degree (x y : Real M) : Bounded (degree x) y ↔ TLe x y :=
  ⟨fun ⟨_,e,h⟩ => (sameDegree e).trans h,fun h => ⟨x,rfl,h⟩⟩

theorem boundedD {Γ : Type u} {C : Ctx M Γ} {d : Γ → M.obj} {b : Γ → Real M}
    (hd : V C d) (hb : RV C b) : D C (fun t => Bounded (d t) (b t)) := by
  apply D.exR
  let x := RV.view (V.last C)
  exact (hd.up.eq (V.degree x)).and (D.TLe x hb.up)

/-- This is the other half of the common-lower argument: every genuine
    source entry avoids all the fixed target bases simultaneously. -/
def PhysicalAvoid (A B : ListCode M) (i j r : M.obj) :=
  ¬Bounded (physicalDegree A r i) (B.baseAt (lo (asN M j)))

theorem physicalAvoidD {Γ : Type u} {C : Ctx M Γ} (A B : ListCode M)
    {i j r : Γ → M.obj} (hi : V C i) (hj : V C j) (hr : V C r) :
    D C (fun t => PhysicalAvoid A B (i t) (j t) (r t)) :=
  (boundedD (physicalDegreeV A hr hi) (baseAtV B (Num.norm hj))).neg

theorem physical_avoids (A B : ListCode M) (ad : AD M) :
    IU222FO.Typical M (nativeSites A) (fun r => ∀ i, M.mem i (nativeSites A) →
      ∀ j, M.mem j (nativeSites B) → PhysicalAvoid A B i j r) := by
  let ca : IU222FO.CountableIn M (nativeSites A) := ⟨nativeNumbering A,native_numbered A⟩
  let cb : IU222FO.CountableIn M (nativeSites B) := ⟨nativeNumbering B,native_numbered B⟩
  let f := IU222FO.fair_facts_of_ad M ad
  apply f.simultaneous ca ca
  · exact D.all ((V.last (base M).up).mem (V.const (nativeSites B)) |>.imp
      (physicalAvoidD A B (V.root M).up.up (V.last (base M).up) (V.last (base M)).up))
  intro i hi
  apply f.simultaneous ca cb
  · exact physicalAvoidD A B (V.const i) (V.root M).up (V.last (base M))
  intro j _
  exact (Joined224.lower_null hi (nativeBases A) (B.baseAt (lo (asN M j)))).imp
    fun r _ h e => h ((bounded_degree _ _).mp e)

def SourceAvoid (A B : ListCode M) (a : M.obj) :=
  ∀ i j : N M, A.Pos i → B.Pos j → ¬Bounded (get a i) (B.baseAt (lo j))

theorem draw_avoids_target_bases (A B : ListCode M) (ad : AD M) :
    Full (fun r => ∀ a, Draw A r a → SourceAvoid A B a) := by
  let P := fun r => ∀ i, M.mem i (nativeSites A) →
    ∀ j, M.mem j (nativeSites B) → PhysicalAvoid A B i j r
  have p : D (base M) P := by
    unfold P
    apply D.all; apply D.imp ((V.last (base M)).mem (V.const _))
    apply D.all; apply D.imp ((V.last (base M).up).mem (V.const _))
    exact physicalAvoidD A B (V.last (base M)).up (V.last (base M).up) (V.root M).up.up
  refine (numbered_typical_to_full ad (native_numbered A)
    (IU222FO.Dyadic.sample_region (nativeSites A) (nativeNumbering A) p)
    (physical_avoids A B ad)).mono ?_
  intro r h a w i j hi hj
  have t := h i.v (native_site_mem A i hi) j.v (native_site_mem B j hj)
  unfold PhysicalAvoid at t
  rwa [asN_v,native_physicalDegree A r hi,← w.2 _ hi] at t

/-- An actual source degree is a mark precisely when it is below
    the specified output degree. -/
def Mark (a b : M.obj) (i j : N M) :=
  ∃ x : Real M, get a i = degree x ∧ Under x (get b j)

theorem draw_mark_legal {A B : ListCode M} {r : Real M} {a b : M.obj}
    {i j : N M} (h : Draw A r a) (hi : A.Pos i) (hj : B.Pos j)
    (t : BaseTest A B b) (m : Mark a b i j) : Legal A B (lo i) (lo j) := by
  obtain ⟨x,e,y,d,f⟩ := m
  have v : TLe (join (A.baseAt (lo i)) (row r i)) x :=
    sameDegree ((h.2 _ hi).symm.trans e)
  exact t i j hi hj ⟨y,d,((join_l _ _).trans v).trans f⟩

theorem marks_disjoint {A B : ListCode M} {a b : M.obj}
    (s : SourceAvoid A B a) (t : PairTest B b) {i j k : N M}
    (hi : A.Pos i) (hj : B.Pos j) (hk : B.Pos k) (ne : j ≠ k) :
    ¬ (Mark a b i j ∧ Mark a b i k) := by
  rintro ⟨⟨x,e,p⟩,⟨y,f,z,v,w⟩⟩
  have h : TLe x y := sameDegree (e.symm.trans f)
  have both := (t j k hj hk ne).2 x p ⟨z,v,h.trans w⟩
  exact s i j hi hj ⟨x,e,both.1⟩

/-- Both directionally relevant order restrictions hold on one full
    event of the actual source law, for every output representative.
    No localization, abstract support matrix, or extraction is assumed. -/
def MarkGeometry (A B : ListCode M) (a b : M.obj) :=
  PairTest B b ∧
  (∀ i j : N M, A.Pos i → B.Pos j → Mark a b i j → Legal A B (lo i) (lo j)) ∧
  ∀ i j k : N M, A.Pos i → B.Pos j → B.Pos k → j ≠ k →
    ¬ (Mark a b i j ∧ Mark a b i k)

theorem pushed_disjoint_marks {A B : ListCode M} {F : M.obj} (ad : AD M)
    (arrow : Arrow A B F) (push : Pushes A B F) :
    Full (fun r => ∀ a, Draw A r a → SourceAvoid A B a ∧
      (∃ b, Rows B b ∧ read M F (orbitOf A a) = orbitOf B b) ∧
      ∀ b, Rows B b → read M F (orbitOf A a) = orbitOf B b → MarkGeometry A B a b) := by
  apply (IU225.FullBoth.full_both (draw_avoids_target_bases A B ad)
    (pushed_pair_base_test ad arrow push)).mono
  intro r ⟨s,t⟩ a ha
  obtain ⟨e,v⟩ := t a ha
  refine ⟨s a ha,e,?_⟩
  intro b hb eq
  obtain ⟨pairs,base⟩ := v b hb eq
  exact ⟨pairs,fun _ _ hi hj h => draw_mark_legal ha hi hj base h,
    fun _ _ _ hi hj hk n => marks_disjoint (s a ha) pairs hi hj hk n⟩

end IU225.OrbitPairTest
