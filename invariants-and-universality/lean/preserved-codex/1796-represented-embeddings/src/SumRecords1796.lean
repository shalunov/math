import SeparateDecoders1796

noncomputable section
namespace IU1796.WordHost
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension UniformSpace
open FixedCardinal FixedCardinal.SectionHost IU1796.Selector
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}}

variable {X : Axis.{u}} {V : Field.{u}} {r : ℝ}
open IU179

def indexAt (l : Gen X → Label.{u}) (m k : ℕ) (x : ∀ i, X m i) (i : Fin (m+2)) :=
  l ⟨(m,k),i,erase x i⟩

theorem at_sum (f : Frame V r) (z : Point.{u}) {n : ℕ} (v : Fin n → Label.{u}) :
    f.N z (∑ i, Selector.basis (v i)) = ‖∑ i, V.v z (v i)‖ := by
  let w : Free.{u} := Multiplicative.ofAdd (∑ i, Finsupp.single (v i) (1 : ℤ))
  have e : words w = ∑ i, Selector.basis (v i) := by
    change cast (∑ i, Finsupp.single (v i) (1 : ℤ)) = _
    simp only [map_sum,cast_single,Int.cast_one,Selector.basis]
  rw [← e,f.integral]
  change ‖ev V z (∑ i, Finsupp.single (v i) (1 : ℤ))‖ = _
  simp [map_sum,ev]

def extent (r : ℝ) (m : ℕ) : ℝ := (↑(m+2 : ℕ) : ℝ) ^ (1/r - 1/2)

def Reads (G : Generic M C.{u}) (A : BitTable X) (l : Gen X → Label.{u})
    (r : ℝ) (a : Selector.Row.{u}) : Prop :=
  ∀ (h : Selector.Closed M) (E : Type u) [NormedAddCommGroup E] [NormedSpace ℚ E]
    (π : Selector.carrier h →ₗ[ℚ] E), Form h G a π →
    ∀ (m k : ℕ) (x : ∀ i, X m i), Has M x →
    ∃ y : Fin (m+2) → Selector.carrier h,
      (∀ i, (y i).val = Selector.basis (indexAt l m k x i)) ∧
      (G.holds (A m x k) → ‖∑ i, π (y i)‖ ≤ extent r m) ∧
      (‖∑ i, π (y i)‖ < 1 → G.holds (A m x k))

theorem reads (A : BitTable X) (l : Gen X → Label.{u}) (f : Frame V r)
    (rec : ∀ z, Records (sample A z) r (V.v z ∘ l)) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, Reads G A l r (cuts f) := by
  classical
  filter_upwards [snapshot f,countably fun m => countably fun k =>
    diagonalS fun x => countably fun i => has (Selector.basis (indexAt l m k x i))]
    with M s b G h E _ _ π form m k x hx
  let y (i) : Selector.carrier h := ⟨_,b m k x hx i⟩
  let a := ∑ i, y i
  obtain ⟨g,_,read⟩ := s G h
  have v := read a
  have t (q : ℚ) := ((cut_read v q).symm.trans (form.2 a q))
  have e : g a = ‖π a‖ := le_antisymm
    (le_of_forall_rat_lt_imp_le fun q u => ((t q).mp u).le)
    (le_of_forall_rat_lt_imp_le fun q u => ((t q).mpr u).le)
  have j : a.val = ∑ i, Selector.basis (indexAt l m k x i) := by
    unfold a; rw [Submodule.coe_sum]
  have d : Holds G (fun z => ‖∑ i, V.v z (indexAt l m k x i)‖ = ‖∑ i, π (y i)‖) := by
    apply v.mono
    intro z hz
    rw [j,at_sum,e] at hz
    simpa only [a,map_sum] using hz
  refine ⟨y,fun i => rfl,fun u => ?_,fun u => ?_⟩
  · have bit : Holds G (fun z => z ∈ Cohen.carrier (A m x k)) :=
      G.mono (le_truth fun _ c => c) u
    obtain ⟨z,zv,zp⟩ := (d.both bit).witness
    rw [← zv]
    exact (rec z m k x).1 (decide_eq_true zp)
  · refine G.mono (truth_le ?_) d
    intro z zv
    by_contra hn
    exact (zv.trans_lt u).not_ge ((rec z m k x).2 (decide_eq_false hn))

end IU1796.WordHost
