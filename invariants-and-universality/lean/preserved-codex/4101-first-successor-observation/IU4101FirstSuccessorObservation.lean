import IU4101SuccessorPrefix
import IU4101LookupSeparation

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology
open IU4101ZeroPrefix IU4101SuccessorPrefix IU4101LookupSeparation 
open IU4101ChartLift IU4101BottomRecords IU4101BottomWords IU4102.Native Classical
noncomputable section
namespace IU4101FirstSuccessorObservation
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 14000000
set_option maxRecDepth 9000
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def Holds (z D S e : M.obj) :=
  ∃ k : N M, M.mem k.v S ∧ e = (nameAt z D (IU823FO.S k)).v

theorem holds_code {z D S e : Γ → M.obj} (dz : V A z) (dd : V A D) (ds : V A S) (de : V A e) :
    IU823FO.D A (fun t => Holds (z t) (D t) (S t) (e t)) := by
  apply IU823FO.D.exN
  let k := Num.norm (V.last A)
  exact (k.v.mem ds.up).and (de.up.eq (name_at_code dz.up dd.up k.s).v)

def rho (z D mask : M.obj) (j : N M) :=
  if Holds z D mask (nameAt z D j).v then S (1 : N M) else 0

theorem rho_code {z D S : Γ → M.obj} {j : Γ → N M}
    (dz : V A z) (dd : V A D) (ds : V A S) (dj : Num A j) :
    Num A (fun t => rho (z t) (D t) (S t) (j t)) := by
  unfold rho
  exact Num.cond (holds_code dz dd ds (name_at_code dz dd dj).v) (Num.const _) (Num.const 0)

theorem rho_obs (z D S : M.obj) (j : N M) :
    rho z D S j = IU823FO.S (1 : N M) ↔ Holds z D S (nameAt z D j).v := by
  unfold rho
  by_cases h : Holds z D S (nameAt z D j).v
  · simp [h]
  · simp only [h,ite_false,iff_false]
    exact (sn (1 : N M)).symm

theorem tagged_hold_value {P : RawPlan M} {Y z D S : M.obj}
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (za : M.mem z P.a) (zv : IU4102.void z) (dx : M.mem D P.X) (k : N M) :
    Holds z D S (nameAt z D (IU823FO.S k)).v ↔
      SelectedRange z D S (read M (read M D z) k.v) := by
  constructor
  · rintro ⟨j,js,eq⟩
    rw [name_read_vertex,name_read_vertex] at eq
    let q := physical_zero_roster za zv dx
    exact ⟨j,js,zero_encode_inj P.H hy (IU4103.typed q (legal_read_old q k.ok)).2
      (IU4103.typed q (legal_read_old q j.ok)).2 (letter_readback (Real.ext eq))⟩
  · rintro ⟨j,js,eq⟩
    refine ⟨j,js,?_⟩
    simp only [name_read_vertex,eq]

theorem dummy_not_selected {z D S₀ : M.obj} :
    ¬ Holds z D S₀ (nameAt z D 0).v := by
  rintro ⟨i,_,e⟩
  rw [name_read_dummy,name_read_vertex] at e
  exact dummy_ne_letter _ (Real.ext e)

theorem full_rho_same_set {P : RawPlan M} {Y z D T U : M.obj}
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (za : M.mem z P.a) (zv : IU4102.void z) (dx : M.mem D P.X) :
    (∀ j : N M, rho z D T j = rho z D U j) ↔
      (∀ e, SelectedRange z D T e ↔ SelectedRange z D U e) := by
  constructor
  · intro eq
    have value (j : N M) :=
      (tagged_hold_value hy za zv dx (S:=T) j).symm.trans
        ((rho_obs z D T (S j)).symm.trans
          ((eq (S j) ▸ Iff.rfl : rho z D T (S j) = S (1 : N M) ↔ rho z D U (S j) = S (1 : N M)).trans
            ((rho_obs z D U (S j)).trans (tagged_hold_value hy za zv dx (S:=U) j))))
    intro e
    constructor
    · rintro ⟨j,jt,rfl⟩; exact (value j).mp ⟨j,jt,rfl⟩
    · rintro ⟨j,ju,rfl⟩; exact (value j).mpr ⟨j,ju,rfl⟩
  · intro eq j
    unfold rho
    rcases casesN j with rfl|⟨k,rfl⟩
    · rw [ite_eq_right dummy_not_selected,ite_eq_right dummy_not_selected]
    · have h := (tagged_hold_value hy za zv dx (S:=T) k).trans
        ((eq _).trans (tagged_hold_value hy za zv dx (S:=U) k).symm)
      by_cases h' : Holds z D T (nameAt z D (S k)).v
      · exact (ite_eq_left h').trans (ite_eq_left (h.mp h')).symm
      · exact (ite_eq_right h').trans (ite_eq_right (fun v => h' (h.mpr v))).symm


def Observations (z i D w : M.obj) (idx : N M) :=
  rho z D (read M (read M D i) (read M w (lo idx).v)) (hi idx)

theorem observations_inside (z i D w : M.obj) :
    Inside (Observations z i D w) := by
  let c := Num.norm (V.root M)
  exact graph_exists (rho_code (V.const z) (V.const D)
    (((V.const D).rd (V.const i)).rd ((V.const w).rd c.lo.v)) c.hi)

def TestWord (z D : M.obj) (n : N M) :=
  IU311Internal.tab M n.v (fun j => (nameAt z D (asN M j)).v)

theorem test_word_exact (z D : M.obj) (n : N M) :
    Word n (TestWord z D n) ∧
    ∀ j : N M, j < n → read M (TestWord z D n) j.v = (nameAt z D j).v := by
  have h := IU311Internal.tab_spec n.v
    (name_at_code (V.const z) (V.const D) (Num.norm (V.root M))).v
  refine ⟨⟨h.1,fun j hj => ?_⟩,fun j hj => ?_⟩
  · change M.mem (read M (IU311Internal.tab M n.v (fun t => (nameAt z D (asN M t)).v)) j) _
    rw [h.2 _ hj]
    exact (IU311Internal.real_iff _ _).mpr ⟨_,rfl⟩
  · change read M (IU311Internal.tab M n.v (fun t => (nameAt z D (asN M t)).v)) j.v = _
    rw [h.2 _ hj,asN_v]

/-- Actual finite main-word observations suffice simultaneously for all
    selected physical first-successor masks in one diagram. This is the
    literal no-parent half of the finite witness claim: entries are named
    letters of the actual bottom alphabet and compare semantic selected
    values, not the indices in a possibly noninjective raw roster. -/
theorem actual_first_successor_testword {P : RawPlan M} {Y z i D w : M.obj}
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (za : M.mem z P.a) (zv : IU4102.void z) (dx : M.mem D P.X) (len : N M) :
    ∃ n W, Word n W ∧ (∀ k : N M, k < n → read M W k.v = (nameAt z D k).v) ∧
      ∀ k l : N M, k < len → l < len →
        let S₀ := read M (read M D i) (read M w k.v)
        let T := read M (read M D i) (read M w l.v)
        ((∀ j : N M, j < n → (Holds z D S₀ (read M W j.v) ↔ Holds z D T (read M W j.v))) ↔
          ∀ v, SelectedRange z D S₀ v ↔ SelectedRange z D T v) := by
  obtain ⟨n,hn⟩ := finite_visible_restriction (observations_inside z i D w) len
  have wr := test_word_exact z D n
  refine ⟨n,TestWord z D n,wr.1,wr.2,fun k l hk hl => ?_⟩
  let S₀ := read M (read M D i) (read M w k.v)
  let T := read M (read M D i) (read M w l.v)
  have zrho (j : N M) :
      (Holds z D S₀ (nameAt z D j).v ↔ Holds z D T (nameAt z D j).v) ↔
        rho z D S₀ j = rho z D T j := by
    constructor
    · intro e
      unfold rho
      by_cases h : Holds z D S₀ (nameAt z D j).v
      · exact (ite_eq_left h).trans (ite_eq_left (e.mp h)).symm
      · exact (ite_eq_right h).trans (ite_eq_right (fun x => h (e.mpr x))).symm
    · intro e
      exact (rho_obs _ _ _ _).symm.trans
        ((iff_of_eq (congrArg (fun d => d = S (1 : N M)) e)).trans (rho_obs _ _ _ _))
  have fin :
      (∀ j : N M, j < n → rho z D S₀ j = rho z D T j) ↔
      ∀ j : N M, rho z D S₀ j = rho z D T j := by
    simpa only [Observations,lo_cp,hi_cp,S₀,T] using hn k l hk hl
  refine Iff.trans ?_ (fin.trans (full_rho_same_set hy za zv dx))
  constructor
  · intro good j jn
    exact (zrho j).mp ((wr.2 _ jn) ▸ good j jn)
  · intro good j jn
    exact ((wr.2 _ jn).symm ▸ (zrho j).mpr (good j jn))

end IU4101FirstSuccessorObservation
