import ExtensionOpens1636

/-! The interpreted Fσ bit projection. One set in the extension gives
every closed-union test, and the square acts on the full powerset. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632 IU1633 IU1633.Names Steps
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

def BitTests {U : Ultra A} (D O : Obj U) : Prop :=
  IsOpenFamily O ∧ ∀ x ∈ reals U, ∀ y ∈ reals U, ∀ z, Edge D (opair x y) z →
    ∀ i ∈ naturals U, i ∈ z ↔ ∃ j ∈ naturals U, ¬ Edge O (opair i j) (opair x y)

theorem interpret_bits (w : OpenTable A) (x y z : RealName A)
    (e : ∀ n, z n = ⨆ m, (openValue (w n m) (two x y))ᶜ) :
    ∀ i ∈ naturals U, i ∈ R U z ↔ ∃ j ∈ naturals U,
      ¬ Edge (obj U (opens w)) (opair i j) (opair (R U x) (R U y)) := by
  let f (i : Name A) := ⨆ m : ℕ, (event w i (num m) x y)ᶜ
  have hf : Stable f :=
    Stable.any (f := fun m i => (event w i (num m) x y)ᶜ)
      fun _ => (stable_i _ _ _ _).not
  have h (i : Name A) : (∃ j ∈ naturals U,
      ¬ Edge (obj U (opens w)) (opair (obj U i) j) (opair (R U x) (R U y))) ↔ U.holds (f i) :=
    exists_nat U (stable_j w i x y).not
      (Q := fun j => ¬ Edge (obj U (opens w)) (opair (obj U i) j) (opair (R U x) (R U y)))
      (fun j => by rw [event_obj,U.neg])
  let Q (i : Obj U) := i ∈ R U z ↔ ∃ j ∈ naturals U,
      ¬ Edge (obj U (opens w)) (opair i j) (opair (R U x) (R U y))
  refine (forall_nat U ((Stable.inside (real z)).iffB hf) (Q := Q)
    (fun i => by dsimp only [Q];rw [h,iff_at,R,mem_obj])).mpr (U.up (le_iInf fun n => ?_) U.top)
  rw [bit_num]
  simp only [f,event_at,iffB,e,himp_self,inf_top_eq,le_refl]

def FSigmaSquare (U : Ultra A) : Prop := ∃ D O : Obj U, UniversalSquare U D ∧ BitTests D O

theorem fsigma_graph {W : Name A} (ht : NamedBits W) (h : RealHost W) :
    ∃ (D : Obj U) (w : OpenTable A), UniversalSquare U D ∧ BitTests D (obj U (opens w)) ∧
      ∀ x y, Edge D (opair (R U x) (R U y)) (R U (readRows (test W) (two x y))) := by
  have bits (n : ℕ) : ∃ g : ℕ → Cyl → A, ∀ t : Fin 2 → RealName A,
      readRows (test W) t n = ⨆ m, (openValue (g m) t)ᶜ := by
    obtain ⟨d,_,hd,he⟩ := ht n
    obtain ⟨g,hg⟩ := (fsigma_iff _ d).mpr hd
    exact ⟨g,fun t => (he t).symm.trans (hg t)⟩
  choose w hw using bits
  obtain ⟨D,hD,hgraph⟩ := universal U h
  refine ⟨D,w,hD,⟨open_family U w,?_⟩,hgraph⟩
  intro x hx y hy z hz
  obtain ⟨a,rfl⟩ := (real_chart U).all x hx
  obtain ⟨b,rfl⟩ := (real_chart U).all y hy
  rw [hD.1.unique hz (hgraph a b)]
  exact interpret_bits U w a b _ (fun n => hw n (two a b))

theorem fsigma {L : Hosts.Ladder} {W : Name A} (h : ModelData A L W) : FSigmaSquare U := by
  obtain ⟨D,w,hD,hw,_⟩ := fsigma_graph U h.test.2.2.2.1 h.reals
  exact ⟨D,_,hD,hw⟩
end IU.Model1636.Extension
