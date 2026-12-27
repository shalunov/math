import RowPieces1795
import BlockClarkson
import Decoder

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {n S₀ F₀ A₀ Z₀ R₀ bank T t x₀ y₀ b a U₀ W W₀ E δ ν β h f F P₀ : S.{u}}
  {k : ℕ} {D₀ : DomainsOn V O Θ K}

variable {l : Digit.{u} k → S.{u}} {w : S.{u}}

def scale (k : ℕ) (_ : Digit.{u} k) := (k : ℝ) ^ (-(1/2 : ℝ))

def rowLength {R : Type*} [AddCommGroup R] [One R] (m : AddGroupNorm R)
    (p : ℝ) (V n Θ S₀ F₀ T w : S.{u}) (l : Digit.{u} k → S.{u}) :=
  IU179.Packing.length (AllowedOn V n Θ S₀ F₀ T w l) m (scale k) p
    (∑ i : Digit.{u} k, Finsupp.single i 1)

/-- Numerical evaluation restricted to the finite support of a single
row. Its allowed pieces are given by actual sets in V. -/
theorem rowLength_eq {R : Type*} [AddCommGroup R] [One R] (norm : AddGroupNorm R)
    (unit : norm 1 = 1) {p : ℝ} (hp : 2 < p)
    (c : Frame V m) (ho : O ∈ V) (down : ∀ n ∈ O, Normalize.sub n O) (hk : 0 < k)
    (sl : Slice V (N.tick k) Θ S₀ F₀) (hx : x₀ ∈ S₀)
    (r : RowFaces V N k Θ F₀ x₀ l) (fn : SetFunction S₀ Rl T)
    (hy : y₀ ∈ V) (edge : pairSet x₀ y₀ ∈ T) :
    let d := rowLength norm p V (N.tick k) Θ S₀ F₀ T w l
    (w ∈ y₀ → d = (k : ℝ) ^ (1/p - 1/2)) ∧ (w ∉ y₀ → d = 1) := by
  let D := AllowedOn V (N.tick k) Θ S₀ F₀ T w l
  have card : (Finset.univ : Finset (Digit.{u} k)).card = k := by simp [Digit]
  constructor
  · intro mark
    refine IU179.Packing.marked_length D (scale k) p norm (singlePart c sl.faces r)
      hp unit hk card (fun _ _ => rfl) ?_
    intro t ht
    let : DecidableEq (Digit.{u} k) := fun i j => Classical.propDecidable (i = j)
    obtain ⟨d,_,_,u,v⟩ := ht
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact markedSeparate c sl hx r fn edge mark u (v _ (Finset.mem_inter.mp hi).2)
      (v _ (Finset.mem_inter.mp hj).2)
  intro unmarked
  exact IU179.Packing.unmarked_length D (scale k) p norm hp unit hk card (fun _ _ => rfl)
    (fullPart c ho down sl hx r hy edge unmarked)

theorem primeUnit {q : ℕ} (hq : q.Prime) : (1 : AddGroupNorm (ZMod q)) 1 = 1 := by
  have : Fact (1 < q) := ⟨hq.one_lt⟩
  rw [AddGroupNorm.apply_one, ite_eq_right one_ne_zero]

theorem rowClarkson (c : Frame V m) (sl : Slice V (N.tick k) Θ S₀ F₀)
    (r : RowFaces V N k Θ F₀ x₀ l) (T w : S.{u}) (hk : 0 < k) (p : ℝ) (hp : 2 < p)
    (x y : Digit.{u} k →₀ ℝ) :
    letI := IU179.realNorm (AllowedOn V (N.tick k) Θ S₀ F₀ T w l) (singlePart c sl.faces r)
      (scale k) (fun _ => by unfold scale; positivity) p hp
    ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ p + ‖(2 : ℝ)⁻¹ • (x - y)‖ ^ p ≤
      (‖x‖ ^ p + ‖y‖ ^ p) / 2 := by
  let D := AllowedOn V (N.tick k) Θ S₀ F₀ T w l
  have hered : ∀ ⦃s t⦄, s ⊆ t → D t → D s := by
    rintro s t h ⟨d,hd,u,v,g⟩
    exact ⟨d,hd,u,v,fun i hi => g _ (h hi)⟩
  exact IU179.realClarkson D hered (singlePart c sl.faces r)
    (scale k) (fun _ => by unfold scale; positivity) p hp x y

end IU1795.Ordinary.Transport
end
