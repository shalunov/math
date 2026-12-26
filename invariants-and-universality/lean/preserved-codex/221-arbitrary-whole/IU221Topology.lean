import IU221Product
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


def completeTape (I e : M.obj) (x y : Real M) :=
  tape (fun i => if Used M I e i then bit x i else bit y i)

theorem completionD (I e : M.obj) (u : RV A x) (v : RV A y) :
    RV A (fun t => completeTape I e (x t) (y t)) := by
  unfold completeTape; apply FnV.tape
  let j := Num.norm (V.last A)
  exact Num.cond (usedD I e j) (bitD u.up j) (bitD v.up j)

theorem completion_bit (I e : M.obj) (x y : Real M) (j : N M) :
    bit (completeTape I e x y) j = if Used M I e j then bit x j else bit y j := by
  let i := Num.norm (V.root M)
  have h : Inside (fun i => if Used M I e i then bit x i else bit y i) :=
    graph_exists (Num.cond (usedD I e i) (bitD (RV.const _) i) (bitD (RV.const _) i))
  rw [completeTape,h.bit_tape]
  split <;> exact bit_bool _ _

theorem completion_move {x y u v : Real M} {n : N M} (a : Same I e x y n)
    (b : Agree u v n) : Agree (completeTape I e x u) (completeTape I e y v) n := by
  intro i l
  rw [completion_bit,completion_bit,b _ l]
  split
  · exact a i l ‹_›
  · rfl

theorem completion_eq (I e : M.obj) (x y : Real M) :
    sample I e (completeTape I e x y) = sample I e x :=
  same_all fun _ i _ h => by rw [completion_bit,ite_eq_left h]

theorem complete_rect {U : Real M} (d : Dense U) (I e : M.obj) (i u v : N M) :
    ∃ y x, InCyl y v ∧ InCyl x u ∧ OpenAt U i (completeTape I e x y) := by
  let x := unword u
  let y := unword v
  obtain ⟨z,h,t⟩ := d i (Cyl (completeTape I e x y) (plus (lo u) (lo v)))
  have g := agreeCyl h
  refine ⟨completeTape I e y z,completeTape I e z x,?_,?_,?_⟩
  · intro j hj
    rw [completion_bit,← g j (tll hj (leQ _ _)),completion_bit]
    split <;> exact unword_cyl _ _ hj
  · intro j hj
    rw [completion_bit,← g j (tll hj (leP _ _)),completion_bit]
    split <;> exact unword_cyl _ _ hj
  have eq : completeTape I e (completeTape I e z x) (completeTape I e y z) = z := by
    apply Real.by_bit
    intro j
    rw [completion_bit,completion_bit,completion_bit]
    split <;> rfl
  rwa [eq]

theorem category_sites (I e : M.obj) {U : Real M} (d : Dense U) :
    ∃ B, SitesOnly I e B ∧ Dense B ∧ ∀ x, AllOpen B x →
      ∃ y, sample I e y = sample I e x ∧ AllOpen U y := by
  let P (j : N M) (y : Real M) :=
    ∃ x, InCyl x (hi j) ∧ OpenAt U (lo j) (completeTape I e x y)
  have defin : ChoiceDef M P := by
    intro Γ A i x h r
    apply D.exR
    let a := RV.view (V.last A)
    exact (inCylD a h.up.hi).and (openD (RV.const _) h.up.lo (completionD I e a r.up))
  have op (j) : Overt (P j) := by
    rintro y ⟨x,hx,q⟩
    obtain ⟨m,hm⟩ := openO _ _ _ q
    exact ⟨m,fun z hz => ⟨x,hx,hm _ (completion_move (fun _ _ _ => rfl) hz)⟩⟩
  obtain ⟨V,g⟩ := open_code defin op
  have dv : Dense V := by
    intro j v
    obtain ⟨y,x,p,q,h⟩ := complete_rect d I e (lo j) (hi j) v
    exact ⟨y,p,(g j y).mpr ⟨x,q,h⟩⟩
  obtain ⟨y,hy⟩ := dense_point dv
  obtain ⟨B,s,v⟩ := test_bank (I:=I) (e:=e)
    (P:=fun j n x => stage U j n (completeTape I e x y))
    (fun j n x => stageD (RV.const _) j n (completionD _ _ x (RV.const _)))
    (fun _ _ _ l _ => stage_mono l _)
    (fun _ _ _ _ r => stageL _ _ _ _ _ (completion_move r (fun _ _ => rfl)))
  have eq (j x) : OpenAt B j x ↔ OpenAt U j (completeTape I e x y) := by
    rw [covered,covered]
    exact exists_congr fun n => v _ n _
  refine ⟨B,s,fun i w => ?_,fun x h =>
    ⟨_,completion_eq I e x y,fun j => (eq _ _).mp (h j)⟩⟩
  have t := (g _ _).mp (hy (cp i w))
  simp only [P,hi_cp,lo_cp] at t
  obtain ⟨x,a,b⟩ := t
  exact ⟨x,a,(eq _ _).mpr b⟩

/-- Basic neighborhoods on the actual row graphs inspect coordinates of bounded address. -/
def Near (M : Model.{u}) (I e r s : M.obj) (n : N M) :=
  ∀ i, M.mem i I → ∀ j, cp (serial M e i) j < n →
    bit (IU222FO.row M r i) j = bit (IU222FO.row M s i) j

def ArrayStage (I e : M.obj) (B : Real M) (j n : N M) (r : M.obj) :=
  ∃ x, sample I e x = r ∧ stage B j n x

def ArrayOpen (I e : M.obj) (B : Real M) (j : N M) (r : M.obj) :=
  ∃ n, ArrayStage I e B j n r

def ProductDense (I e : M.obj) (B : Real M) :=
  ∀ j n r, IU222FO.Rows M I r → ∃ s, IU222FO.Rows M I s ∧ Near M I e r s n ∧ ArrayOpen I e B j s

theorem near_iff {x y : Real M} {n : N M} :
    Near M I e (sample I e x) (sample I e y) n ↔ Same I e x y n := by
  constructor
  · rintro d _ l ⟨i,hi,j,rfl⟩
    simpa only [sample_bit hi] using d i hi j l
  intro h i hi j l
  rw [sample_bit hi,sample_bit hi]
  exact h _ l ⟨i,hi,j,rfl⟩

theorem array_open {B : Real M} (h : Numbered M I e) (s : SitesOnly I e B)
    {j : N M} {r : M.obj} (u : ArrayOpen I e B j r) :
    ∃ n, ∀ t, IU222FO.Rows M I t → Near M I e r t n → ArrayOpen I e B j t := by
  obtain ⟨n,x,rfl,hx⟩ := u
  refine ⟨n,fun t ht g => ?_⟩
  obtain ⟨y,rfl⟩ := sample_onto h ht
  exact ⟨n,y,rfl,s _ _ _ _ (near_iff.mp g) hx⟩

theorem product_dense {B : Real M} (h : Numbered M I e) (d : Dense B) :
    ProductDense I e B := by
  intro j n r hr
  obtain ⟨x,rfl⟩ := sample_onto h hr
  obtain ⟨y,p,q⟩ := d j (Cyl x n)
  obtain ⟨m,t⟩ := (covered _ _ _).mp q
  exact ⟨_,sample_rows I e y,near_iff.mpr (fun i l _ => agreeCyl p _ l),m,y,rfl,t⟩

end IU221FO
