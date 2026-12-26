import IU221Fair
open IU16410 IU823FO IU821FO IU222FO
noncomputable section
namespace IU221FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}
variable {I e a Y F H : M.obj}


/-- The physical addresses occupied by I. The numbering need not be onto. -/
def Used (M : Model.{u}) (I e : M.obj) (k : N M) :=
  ∃ i, M.mem i I ∧ ∃ j : N M, k = cp (serial M e i) j

theorem usedD (I e : M.obj) : LocalPred M (Used M I e) := by
  intro Γ A i u
  unfold Used serial; jl

theorem site_inj (h : Numbered M I e) {z w : M.obj} (u : M.mem z I) (v : M.mem w I)
    {j k : N M} (t : cp (serial M e z) j = cp (serial M e w) k) : z = w ∧ j = k :=
  ⟨serial_unique h u v (cp_inj t).1,(cp_inj t).2⟩

theorem sample_bit {z : M.obj} (hz : M.mem z I) (e : M.obj) (x : Real M) (j : N M) :
    bit (IU222FO.row M (sample I e x) z) j = bit x (cp (serial M e z) j) := by
  rw [sample_at hz,stripe_bit]

/-- Coding is onto all internal arrays. No external list of members of I occurs. -/
theorem sample_onto (h : Numbered M I e) {r : M.obj} (hr : IU222FO.Rows M I r) :
    ∃ x, sample I e x = r := by
  let P (k : M.obj) := ∃ i, M.mem i I ∧ ∃ j : N M,
    k = (cp (serial M e i) j).v ∧ bit (IU222FO.row M r i) j = 1
  obtain ⟨b,hb⟩ := sep M.omega (p:=P) (by unfold P serial IU222FO.row; jl)
  let x : Real M := ⟨b,fun i hi => ((hb _).mp hi).1⟩
  refine ⟨x,rows_eq (sample_rows _ _ _) hr (fun i hi => ext_one fun j => ?_)⟩
  rw [sample_bit hi,bit_one]
  change M.mem (cp (serial M e i) j).v b ↔ _
  rw [hb,and_iff_right (cp _ _).ok]
  constructor
  · rintro ⟨w,hw,k,t,q⟩
    obtain ⟨rfl,rfl⟩ := site_inj h hi hw (N.ext t)
    exact q
  exact fun q => ⟨i,hi,j,rfl,q⟩

def Same (I e : M.obj) (x y : Real M) (n : N M) :=
  ∀ k, k < n → Used M I e k → bit x k = bit y k

def SitesOnly (I e : M.obj) (B : Real M) :=
  ∀ j n x y, Same I e x y n → stage B j n x → stage B j n y

theorem sameD (I e : M.obj) (u : RV A x) (v : RV A y) (t : Num A i) :
    D A (fun a => Same I e (x a) (y a) (i a)) := by
  let z := Num.norm (V.last A)
  exact D.allN ((z.lt t.up).imp ((usedD I e z).imp ((bitD u.up z).eq (bitD v.up z))))

theorem same_all {x y : Real M} (h : ∀ n, Same I e x y n) :
    sample I e x = sample I e y := by
  refine rows_eq (sample_rows _ _ _) (sample_rows _ _ _) (fun i hi => Real.by_bit fun j => ?_)
  rw [sample_bit hi,sample_bit hi]
  exact h _ _ (next _) ⟨i,hi,j,rfl⟩

theorem same_of_sample {x y : Real M} (h : sample I e x = sample I e y) (n : N M) :
    Same I e x y n := by
  rintro _ _ ⟨i,hi,j,rfl⟩
  rw [← sample_bit hi,← sample_bit hi,h]

def StageD (M : Model.{u}) (P : N M → N M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {x : Γ → Real M},
    Num A i → Num A j → RV A x → D A (fun t => P (i t) (j t) (x t))

theorem test_bank {P : N M → N M → Real M → Prop} (d : StageD M P)
    (inc : ∀ j n m, n ≤ m → ∀ x, P j n x → P j m x)
    (loc : ∀ j n x y, Same I e x y n → P j n x → P j n y) :
    ∃ B, SitesOnly I e B ∧ ∀ j n x, stage B j n x ↔ P j n x := by
  let k := Num.norm (V.root M)
  obtain ⟨B,h⟩ := mark_set (fun j w => P j (lo w) (unword w))
    (d k.lo k.hi.lo (unwordD k.hi))
  have g (j n x) : stage B j n x ↔ P j n x := by
    constructor
    · rintro ⟨w,l,t,c⟩
      exact inc _ _ _ l x (loc _ _ _ _ (fun i r _ => (unword_cyl w).same c i r)
        ((h _ _).mp t))
    · intro v
      refine ⟨Cyl x n,by rw [Cyl,lo_tab]; exact refl _,(h _ _).mpr ?_,own _ _⟩
      rw [show lo (Cyl x n) = n from lo_tab _ _]
      exact loc _ _ _ _ (fun i r _ => agreeCyl (unword_cyl _) i r) v
  exact ⟨B,fun j n x y t l => (g _ _ _).mpr (loc _ _ _ _ t ((g _ _ _).mp l)),g⟩

/-- Compactness along the unused sites turns any null certificate
into one which reads the actual product coordinates alone. -/
theorem fair_sites (I e : M.obj) {E : Real M} (h : Small E) :
    ∃ B, SitesOnly I e B ∧ Small B ∧ ∀ x, ¬AllOpen B x →
      ∃ y, sample I e y = sample I e x ∧ ¬AllOpen E y := by
  let P (j n : N M) (x : Real M) := ∀ y, Same I e x y n → stage E j n y
  have d : StageD M P := by
    intro Γ A i j x a b r
    let z := RV.view (V.last A)
    exact allR ((sameD I e r.up z b.up).imp (stageD (RV.const _) a.up b.up z))
  obtain ⟨B,t,u⟩ := test_bank (I:=I) (e:=e) d
    (fun _ _ _ l _ a y v => stage_mono l y (a y (fun i g => v i (tll g l))))
    (fun _ _ _ _ r a y v => a y (fun i g j => (r i g j).trans (v i g j)))
  refine ⟨B,t,(small_iff _).mpr ?_,fun x hx => ?_⟩
  · intro j n
    apply ll _ ((small_iff E).mp h j n)
    exact stretch_mono _ (size_mono (stageR B j n) (stageR E j n) n
      (fun x r => (u _ _ _).mp r x (fun _ _ _ => rfl)))
  obtain ⟨j,g⟩ := not_forall.mp hx
  have ne (n) : ∃ y, Same I e x y n ∧ ¬stage E j n y := by
    apply Classical.byContradiction
    intro bad
    exact g (stage_open _ ((u j n x).mpr fun y v => not_not.mp fun a => bad ⟨y,v,a⟩))
  obtain ⟨y,q⟩ := nested (P:=fun n y => Same I e x y n ∧ ¬stage E j n y)
    (fun i r => (sameD I e (RV.const _) r i).and
      (stageD (RV.const _) (Num.const _) i r).neg)
    (fun _ _ l y p => ⟨fun i g => p.1 i (tll g l),fun r => p.2 (stage_mono l y r)⟩)
    (fun _ _ _ v z => ⟨fun i b t => (z.1 i b t).trans (v _ b),(stageL _ _ _).neg _ _ v z.2⟩)
    ne
  exact ⟨y,(same_all (fun n => (q n).1)).symm,
    fun r => ((covered _ _ _).mp (r j)).elim fun n v => (q n).2 v⟩

end IU221FO
