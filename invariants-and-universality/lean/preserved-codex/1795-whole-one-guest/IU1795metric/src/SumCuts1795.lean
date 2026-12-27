import FullRow1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {I Z r₀ T S₀ F₀ : S.{u}} {D₁ : DomainsOn V O Θ K}
  {k : ℕ} {l : Digit.{u} k → S.{u}}

variable (L : Rules c W N) {x₀ y₀ : S.{u}} {s₀ : Finset (Site W)}
variable {E : Digit.{u} k → Site W}
open scoped Classical

variable {F : Type} [AddCommGroup F] [DecidableEq F] [One F] [Fintype F]
  {o δ Z₁ ν : S.{u}}

theorem identify {t : List (Digit.{u} k)} (fn : SetFunction W U₀ E₀)
    (sum : SetFunction P₀ U₀ A₀)
    (h : SpikeSum N E₀ A₀ (fun i => cell (N.tick k) (l i) w) t a)
    (v : Images.block (tuple U₀ (N.tick 0) A₀ I₀ o Z₁ δ) E₀ w
      (fun i => pairSet (N.tick k) (l i)) t b) : a.Equiv b := by
  induction t generalizing a b with
  | nil =>
    simp only [SpikeSum,Images.block,tuple] at h v
    exact h.trans v.symm
  | cons i t ih =>
    obtain ⟨_,x,_,y,u⟩ := h
    obtain ⟨_,x',_,y',v'⟩ := v
    exact unique sum ((shift (pairSet_congr (unique fn x x') (ih y y'))).mp u) v'

omit [DecidableEq F] in
theorem sumCoordinates
    (shape : ∀ i, (rep (E i)).Equiv (cell (N.tick k) (l i) w))
    (one : ∀ i, Value N a (cell (N.tick k) (l i) w) (1 : F))
    (off : ∀ x ∈ W, (∀ i, ¬x.Equiv (cell (N.tick k) (l i) w)) → Value N a x (0 : F)) :
    Reads N a (∑ i ∈ Finset.univ.image E, Finsupp.single i (1 : F)) := by
  intro x
  simp only [Finsupp.finsetSum_apply,Finsupp.single_apply,Finset.sum_ite_eq']
  by_cases h : x ∈ Finset.univ.image E
  · rw [ite_eq_left h]
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    have eq (b : S.{u}) : pairSet (rep (E i)) b ∈ a ↔ pairSet (cell (N.tick k) (l i) w) b ∈ a :=
      PSet.Mem.congr_left (pairSet_congr (shape i) (.refl _))
    simpa only [Value,eq] using one i
  rw [ite_eq_right h]
  exact off _ (repMem x) fun i e =>
    h (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,repInj ((shape i).trans e.symm)⟩)

theorem rowTest (ne : (1 : F) ≠ 0) (unit : (1 : AddGroupNorm F) 1 = 1)
    (q : Space V W N F U₀ E₀ P₀ A₀ D₀ I₀)
    (law : L.good = Bundle O Θ V bank) (b : TableBank H C N Θ J I Z r₀ bank)
    (idx : Cells D₁ I W) (sl : Slice V (N.tick k) Θ S₀ F₀)
    (edge : pairSet (N.tick k) T ∈ bank)
    (hw : w ∈ O) (hx : x₀ ∈ S₀) (row : RowFaces V N k Θ F₀ x₀ l)
    (ty : pairSet x₀ y₀ ∈ T) (dist : Distance L F U₀ P₀ Z₁ δ)
    (sum : Images.block (tuple U₀ (N.tick 0) A₀ I₀ o Z₁ δ) E₀ w
      (fun i => pairSet (N.tick k) (l i)) (digits k) a)
    (cut : pairSet (pairSet (N.tick 0) a) t ∈ δ) :
    Strict N t (rowLength (1 : AddGroupNorm F) 4 V (N.tick k) Θ S₀ F₀ T w l) := by
  have hn := (typed b.fn edge).1
  have hk : 1 < k := (N.lt _ _).mp ((b.candidates.arities _).mp hn).2
  obtain ⟨s,f,g,_,p⟩ := slices c D₁ L.omega L.down (N.mem k)
  have faces (x) := (sl.face x).trans ((g.face x).symm.trans (p x))
  obtain ⟨z,hz,v,one,off⟩ := literalRowSum ne q idx hn faces row hw
  let E (i) := pt ((idx.read _ _ _).mpr ⟨hn,(faces _).mp (row i).1,hw⟩)
  have shape (i) : (rep (E i)).Equiv (cell (N.tick k) (l i) w) := repPt _
  have read := sumCoordinates shape one off
  obtain ⟨_,_,h₀,zero,_,fn,_,_,_,_,add,_⟩ := q
  have e := identify fn.1 add.1 v sum
  have u := (shift (pairSet_congr (.refl (N.tick 0)) e)).mpr cut
  have r := dist.read _ h₀ _ hz _ u 0 _ (fun i => zero (rep i)) read
  rw [zero_sub] at r
  have eq (x : Site W →₀ F) : mass L (-x) = mass L x :=
    map_neg_eq_map (packingNorm L) x
  rwa [eq,rowMass L unit (by omega) law b sl edge hw hx row shape ty] at r

end IU1795.Ordinary.Fourth
end
