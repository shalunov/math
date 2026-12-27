import IU225OrbitBaseTest
import IU222Unordered

open IU16410 IU823FO Classical
noncomputable section
namespace IU225.BlockObservation
open IU225 IU225.AEToFull
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 9500000
set_option maxRecDepth 6000

/-- Read the finite set of degree entries in block q using all the
    actual representatives, rather than choosing a representative. -/
def Member (B : ListCode M) (q : N M) (o d : M.obj) :=
  ∃ b, M.mem b o ∧ ∃ i : N M, i < B.len q ∧ d = get b (cp q i)

def block (B : ListCode M) (q : N M) (o : M.obj) : M.obj :=
  pick M.empty fun s => ∀ d, M.mem d s ↔ Member B q o d

theorem member_on_orbit (B : ListCode M) {q : N M} (hq : Has B.dom q) {b : M.obj}
    (hb : Rows B b) (d : M.obj) :
    Member B q (orbitOf B b) d ↔ ∃ i : N M, i < B.len q ∧ d = get b (cp q i) := by
  constructor
  · rintro ⟨c,hc,i,hi,rfl⟩
    have e := ((orbit_spec B b c).mp hc).2.2.symm
    obtain ⟨g,u,k⟩ := e
    have g₀ := (B.pos_pair q i).mpr ⟨hq,hi⟩
    let t := g (cp q i)
    have ht : B.Pos t := u.maps _ g₀
    have l : lo t = q := (u.same _ g₀).trans (lo_cp _ _)
    refine ⟨IU823FO.hi t,by simpa only [l] using ht.2.2,?_⟩
    have z := k (cp q i) g₀
    have eq : cp q (IU823FO.hi t) = t := by rw [← l]; exact ht.1
    rw [eq]; exact z
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨c,hc,v⟩ := normalize B b
    have a : Align B b c := ⟨id,perm_id B,fun j hj => (v j hj).symm⟩
    exact ⟨c,(orbit_spec B b c).mpr ⟨bounded hc (a.symm.rows hb),hc,a⟩,i,hi,
      (v _ ((B.pos_pair _ _).mpr ⟨hq,hi⟩)).symm⟩

theorem blockV {Γ : Type u} {C : Ctx M Γ} (B : ListCode M) {q : Γ → N M} {o : Γ → M.obj}
    (hq : Num C q) (ho : V C o) : V C (fun t => block B (q t) (o t)) := by
  unfold block
  apply V.pick (V.const _)
  apply D.all
  apply D.iff ((V.last C.up).mem (V.last C).up)
  unfold Member
  apply D.ex
  apply D.and ((V.last C.up.up).mem ho.up.up.up)
  apply D.exN
  let i := Num.norm (V.last C.up.up.up)
  exact (i.lt (Num.norm ((V.const B.sizes).rd hq.up.up.up.up.v))).and
    ((V.last C.up).up.up.eq (getV (V.last C.up.up).up (hq.up.up.up.up.cp i)))

theorem block_spec (B : ListCode M) {q : N M} (hq : Has B.dom q) {b : M.obj}
    (hb : Rows B b) (d : M.obj) :
    M.mem d (block B q (orbitOf B b)) ↔ ∃ i : N M, i < B.len q ∧ d = get b (cp q i) := by
  obtain ⟨s,k⟩ := sep (M.power (M.power M.omega))
    (p := fun d => ∃ i : N M, i < B.len q ∧ d = get b (cp q i))
    (by unfold ListCode.len; wfo)
  have w (x) : M.mem x s ↔ ∃ i : N M, i < B.len q ∧ x = get b (cp q i) := by
    rw [k]
    refine and_iff_right_of_imp ?_
    rintro ⟨i,hi,rfl⟩
    obtain ⟨r,er⟩ := hb _ ((B.pos_pair _ _).mpr ⟨hq,hi⟩)
    rw [er]
    apply (M.power_spec _ _).mpr
    intro z hz
    obtain ⟨t,e,_⟩ := (degree_spec _ _).mp hz
    rw [e]
    exact (M.power_spec _ _).mpr t.sub
  unfold block
  have s_eq (x) : M.mem x s ↔ Member B q (orbitOf B b) x :=
    (w x).trans (member_on_orbit B hq hb x).symm
  rw [pick_spec (p := fun s => ∀ d, M.mem d s ↔ Member B q (orbitOf B b) d) s_eq
    (fun z hz => M.ext z s (fun x => (hz x).trans (s_eq x).symm))]
  exact w d

theorem block_finite (B : ListCode M) {q : N M} (hq : Has B.dom q) {b : M.obj}
    (hb : Rows B b) :
    IU222FO.FiniteIn M (block B q (orbitOf B b)) ∧
      IU222FO.DegreeSet M (block B q (orbitOf B b)) := by
  obtain ⟨e,he⟩ := seq_exists M (f := fun i => get b (cp q i)) (by wfo)
  refine ⟨⟨B.len q,e,fun d => (block_spec B hq hb d).trans ?_⟩,?_⟩
  · exact ⟨fun ⟨i,hi,z⟩ => ⟨i,hi,(he _).trans z.symm⟩,
      fun ⟨i,hi,z⟩ => ⟨i,hi,z.symm.trans (he _)⟩⟩
  · intro d hd
    obtain ⟨i,hi,rfl⟩ := (block_spec B hq hb d).mp hd
    exact (hb _ ((B.pos_pair _ _).mpr ⟨hq,hi⟩)).imp fun _ e' => e'.symm

/-- The finite-set-valued map of the original exact Arrow on the same
    source degree-array carrier. -/
def blockMap (A B : ListCode M) (F : M.obj) (q : N M) :=
  IU222FO.array M (arraySpace M) (fun b => block B q (read M F (orbitOf A b)))

theorem blockMap_read (A B : ListCode M) (F : M.obj) (q : N M) {b : M.obj}
    (hb : IU222FO.DegreesAt M (nativeSites A) b) :
    read M (blockMap A B F q) b = block B q (read M F (orbitOf A b)) := by
  have rows : Rows A b := fun i hi =>
    (hb.2 i.v (native_site_mem A i hi)).imp fun _ e => e.symm
  have ex : Exact A b := by
    intro z
    rw [hb.1 z]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have a := (native_sites_spec A i).mp hi
      let j : N M := ⟨i,a.1⟩
      have e : asN M i = j := asN_v j
      exact ⟨j,e ▸ a.2,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i.v,native_site_mem A i hi,rfl⟩
  unfold blockMap
  exact IU222FO.array_read (IU222FO.array_spec
    (blockV B (Num.const q) ((V.const F).rd (orbitV A (V.root M))))) (bounded ex rows)

theorem blockMap_finite {A B : ListCode M} {F : M.obj}
    (f : Arrow A B F) {q : N M} (hq : Has B.dom q) :
    IU222FO.FiniteOutput M (nativeSites A) (blockMap A B F q) := by
  intro b hb
  have rows : Rows A b := fun i hi =>
    (hb.2 i.v (native_site_mem A i hi)).imp fun _ e => e.symm
  obtain ⟨b',v,e⟩ := f.typed _ rows
  rw [blockMap_read A B F q hb,e]
  exact block_finite B hq v

/-- A genuine single block can now consume the shared finite-support
    result, conditional only on the still separate intrinsic two inputs
    of that result, not on an extraction certificate for an Arrow. -/
theorem block_fixed_support {A B : ListCode M} {F : M.obj}
    (ad : AD M) (f : Arrow A B F) {q : N M} (hq : Has B.dom q)
    (s : IU222FO.FiniteSlices M) (c : IU222FO.CaptureFor M (nativeSites A)) :
    ∃ L K Z, IU222FO.Fixed M (nativeSites A) L K Z ∧
      IU222FO.Typical M (nativeSites A) (fun r =>
        IU222FO.Partition M (nativeSites A) (nativeBases A) (blockMap A B F q) L K Z r) := by
  let law := IU222FO.fair_facts_of_ad M ad
  let cnt : IU222FO.CountableIn M (nativeSites A) := ⟨nativeNumbering A,native_numbered A⟩
  have h := blockMap_finite f hq
  have good := IU222FO.regular law s c cnt h (nativeBases A)
  obtain ⟨r,_,v⟩ := IU222FO.realize law cnt good
  exact ⟨_,_,_,IU222FO.fixed h v,good.imp (fun _ _ w => IU222FO.partition h v w)⟩

end IU225.BlockObservation
