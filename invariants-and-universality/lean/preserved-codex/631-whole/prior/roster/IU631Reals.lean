import IU631Iso
open IU16410 IU823FO
open IU823 (U TransitiveZF RealM om)
open IU1082 (nat real)
open IU631 (C Q K X Tag QuotM q)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631FO
universe u
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}
namespace Iso
variable (I : Iso M Z)


theorem realExists (x : Real M) : ∃ r : RealM L, real r.val = I.out x.v := by
  let f := fun n => decide (M.mem (liftN (M:=M) n).v x.v)
  have r : real f = I.out x.v := by
    ext t
    constructor
    · intro h
      obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp (IU823.real_sub _ h)
      rw [← I.lift,← I.elem]
      exact of_decide_eq_true ((IU1082.mem_real _ _).mp h)
    · intro h
      obtain ⟨k,rfl,g⟩ := I.onto h
      obtain ⟨n,e⟩ := I.standard ⟨k,x.sub _ g⟩
      have b : (liftN (M:=M) n).v = k := congrArg N.v e
      rw [← b,I.lift,IU1082.mem_real]
      exact decide_eq_true (by rwa [b])
  exact ⟨⟨f,by rw [r]; exact I.inside _⟩,r⟩

def projectReal (x : Real M) : RealM L := (I.realExists x).choose

theorem project_eq (x : Real M) : real (I.projectReal x).val = I.out x.v :=
  (I.realExists x).choose_spec

def embedReal (r : RealM L) : Real M :=
  ⟨I.inn r.property,by
    intro a h
    rw [I.elem,I.back] at h
    rw [I.elem,I.omega]
    exact IU823.real_sub _ h⟩

theorem project_embed (r : RealM L) : I.projectReal (I.embedReal r) = r := by
  apply Subtype.ext
  apply IU1082.real_injective
  rw [I.project_eq]
  exact I.back _

theorem embed_project (x : Real M) : I.embedReal (I.projectReal x) = x :=
  Real.ext (I.inj ((I.back _).trans (I.project_eq x)))

def binary : Real M ≃ RealM L :=
  ⟨I.projectReal,I.embedReal,I.embed_project,I.project_embed⟩

theorem bit_eq (x y : Real M) (n : ℕ) :
    bit x (liftN n) = bit y (liftN n) ↔
    (I.projectReal x).val n = (I.projectReal y).val n := by
  rw [Bool.eq_iff_iff,← IU1082.mem_real,← IU1082.mem_real,I.project_eq,I.project_eq,
    ← I.lift,← I.elem,← I.elem]
  unfold bit
  by_cases a : M.mem (liftN (M:=M) n).v x.v <;>
    by_cases b : M.mem (liftN (M:=M) n).v y.v <;> simp [a,b,nz,Ne.symm nz]

theorem eventual (x y : Real M) :
    Tail x y ↔ E0 (I.projectReal x).val (I.projectReal y).val := by
  constructor
  · rintro ⟨i,f⟩
    obtain ⟨n,rfl⟩ := I.standard i
    exact ⟨n,fun m h => (I.bit_eq _ _ _).mp (f _ ((I.liftLE _ _).mpr h))⟩
  · rintro ⟨n,f⟩
    refine ⟨liftN n,?_⟩
    intro i h
    obtain ⟨m,rfl⟩ := I.standard i
    exact (I.bit_eq _ _ _).mpr (f m ((I.liftLE _ _).mp h))

theorem quotient (x : Real M) : I.out (cls x) = IU631.cls (I.projectReal x) := by
  ext t
  constructor
  · intro h
    obtain ⟨v,rfl,hv⟩ := I.onto h
    obtain ⟨y,rfl,hy⟩ := (clsSpec _ _).mp hv
    rw [← I.project_eq,IU631.inClass]
    exact (I.eventual _ _).mp hy
  · intro h
    obtain ⟨⟨r,hr⟩,rfl⟩ := ZFSet.mem_range.mp h
    change real r.val ∈ I.out (cls x)
    rw [← I.project_embed r, I.project_eq, ← I.elem, clsSpec]
    exact ⟨_,rfl,(I.eventual _ _).mpr (by rwa [I.project_embed])⟩

theorem realGraph (x : Real M) {G : M.obj} (h : Graph (bit x) G) :
    I.out G = IU823.seqCode (fun n => ((I.projectReal x).val n).toNat) := by
  have ev (n : ℕ) : I.out (bit x (liftN n)).v = nat (((I.projectReal x).val n).toNat) := by
    have t : (I.projectReal x).val n = true ↔ M.mem (liftN (M:=M) n).v x.v := by
      rw [← IU1082.mem_real,I.project_eq,← I.lift,← I.elem]
    unfold bit
    split
    · rename_i e
      rw [t.mpr e]
      exact I.lift 1
    · rename_i e
      rw [Bool.eq_false_iff.mpr (mt t.mp e)]
      exact I.lift 0
  ext t
  rw [IU823.seqCode,IU1082.graph,ZFSet.mem_range]
  constructor
  · intro a
    obtain ⟨u,rfl,hu⟩ := I.onto a
    obtain ⟨i,rfl⟩ := (h _).mp hu
    obtain ⟨n,rfl⟩ := I.standard i
    exact ⟨n,by rw [I.ordered,I.lift,ev]⟩
  · rintro ⟨n,rfl⟩
    rw [← ev,← I.lift,← I.ordered,← I.elem]
    exact (h _).mpr ⟨_,rfl⟩

end Iso
end IU631FO
