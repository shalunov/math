import ExtensionCharts1636

/-! Universal square in the interpreted universe. Arbitrary internal
graph objects are first read by membership bits. No ground presentation
or continuity of the target is assumed. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632 IU1633 IU1633.Names Steps
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

def over (X G x : Name A) : Name A :=
  restrictSet X (fun n => ⨆ y, mem (pair x y) G ⊓ mem n y)

theorem over_eq (X G x n : Name A) :
    mem n (over X G x) = mem n X ⊓ ⨆ y, mem (pair x y) G ⊓ mem n y :=
  restrict_eq (Stable.any (f := fun y n => mem (pair x y) G ⊓ mem n y)
    fun y => (Stable.const _).and (Stable.inside y)) X n

theorem over_sub (X G x : Name A) : sub (over X G x) X = ⊤ := by
  refine top_unique (le_iInf fun i => le_himp_iff.mpr ?_)
  exact inf_le_right.trans ((entry_mem _ i).trans ((over_eq X G x _).le.trans inf_le_left))

theorem over_congr (X G : Name A) {x z : Name A} :
    beq x z ≤ beq (over X G x) (over X G z) := by
  have h (n : Name A) : Stable (fun a => mem n (over X G a)) := by
    simp only [over_eq]
    exact (Stable.const _).and (Stable.any (f := fun y a => mem (pair a y) G ⊓ mem n y)
      fun _ => (stable_edge' _ _).and (Stable.const _))
  exact ext_le (fun n => h n _ _) (fun n => (h n).move (revN inf_le_left) inf_le_right)

theorem over_value {X G x : Name A} {D y : Obj U}
    (h : Arr (obj U G) D (power (obj U X))) (e : Edge (obj U G) (obj U x) y) :
    obj U (over X G x) = y := by
  refine ext U fun a => ?_
  obtain ⟨n,rfl⟩ := onto U a
  rw [mem_obj,over_eq,both,witness U ((stable_edge G x).and (Stable.has n))]
  constructor
  · rintro ⟨_,z,hz⟩
    obtain ⟨he,hn⟩ := (both U).mp hz
    rw [h.unique e ((edge_obj U _ _ _).mpr he)]
    exact hn
  · intro hn
    have hy := (mem_power U _ _).mp (h.bounds e).2
    refine ⟨hy _ hn,?_⟩
    obtain ⟨z,rfl⟩ := onto U y
    exact ⟨z,U.meet ((edge_obj U _ _ _).mp e) hn⟩

def realRead (G x : Name A) := stream (over (check (roster NatIndex)) G x)

theorem read_true {G x : Name A} {D y : Obj U}
    (h : Arr (obj U G) D (reals U)) (e : Edge (obj U G) (obj U x) y) :
    R U (realRead G x) = y :=
  ((eq_obj U).mpr (U.up (revN (normalize_real (over_sub _ _ _).ge)) U.top)).trans
    (over_value U h e)

theorem read_congr {G x z : Name A} {p : A} (h : p ≤ beq x z) :
    Agree p (realRead G x) (realRead G z) :=
  fun _ => (Stable.has _).cut (h.trans (over_congr _ G))

def sq (U : Ultra A) := product (reals U) (reals U)
def squareOf (G : Name A) (x : Fin 2 → RealName A) :=
  realRead G (pair (real (x 0)) (real (x 1)))

theorem square_local (G : Name A) : LocalTable (squareOf G) :=
  fun _ _ _ h => read_congr (paired (real_eq.mpr (h 0)) (real_eq.mpr (h 1)))

theorem unary_graph {f : RealName A → RealName A} (h : LocalMap f) :
    ∃ G, Arr G (reals U) (reals U) ∧ ∀ x, Edge G (R U x) (R U (f x)) :=
  make_graph U (real_chart U) (fun x => real (f x)) (fun _ => (real_chart U).typed _)
    fun _ _ => real_eq.mpr (h _ _ _ (real_eq.mp le_rfl))

def two {I : Type} (x y : I) (i : Fin 2) := if i = 0 then x else y

theorem binary_graph {f : (Fin 2 → RealName A) → RealName A} (h : LocalTable f) :
    ∃ G, Arr G (sq U) (reals U) ∧ ∀ x y, Edge G (opair (R U x) (R U y))
        (R U (f (two x y))) := by
  let g (t : RealName A × RealName A) := real (f (two t.1 t.2))
  have he (i j : RealName A × RealName A) :
      beq (pair (real i.1) (real i.2)) (pair (real j.1) (real j.2)) ≤ beq (g i) (g j) := by
    rw [canonicalPair_beq_eq]
    refine real_eq.mpr (h _ _ _ ?_)
    intro k
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact real_eq.mp inf_le_left
    · exact real_eq.mp inf_le_right
  obtain ⟨G,hG,hg⟩ := make_graph U ((real_chart U).prod U (real_chart U)) g
    (fun _ => (real_chart U).typed _) he
  exact ⟨G,hG,fun x y => by rw [R,R,opair_at]; exact hg (x,y)⟩

def UniversalSquare (D : Obj U) : Prop :=
  Arr D (sq U) (reals U) ∧
  ∀ T : Obj U, Arr T (sq U) (reals U) →
    ∃ F G, Arr F (reals U) (reals U) ∧ Arr G (reals U) (reals U) ∧
    ∀ x ∈ reals U, ∀ y ∈ reals U, ∀ z, Edge T (opair x y) z →
      ∃ a b, Edge F x a ∧ Edge G y b ∧ Edge D (opair a b) z

theorem universal {W : Name A} (h : RealHost W) :
    ∃ D : Obj U, UniversalSquare U D ∧
      ∀ x y, Edge D (opair (R U x) (R U y)) (R U (readRows (test W) (two x y))) := by
  obtain ⟨D,hD,hd⟩ := binary_graph U h.1
  refine ⟨D,⟨hD,?_⟩,hd⟩
  intro T ht
  obtain ⟨t,rfl⟩ := onto U T
  obtain ⟨f,hf,he⟩ := h.2 _ (square_local t)
  obtain ⟨F,hF,h0⟩ := unary_graph U (hf 0)
  obtain ⟨G,hG,h1⟩ := unary_graph U (hf 1)
  refine ⟨F,G,hF,hG,?_⟩
  intro a ha b hb z hz
  obtain ⟨x,rfl⟩ := (real_chart U).all a ha
  obtain ⟨y,rfl⟩ := (real_chart U).all b hb
  refine ⟨_,_,h0 x,h1 y,?_⟩
  rw [opair_at] at hz
  have htwo : (fun i => f i (two x y i)) = two (f 0 x) (f 1 y) := by
    funext i;fin_cases i <;> rfl
  have hread : R U (squareOf t (two x y)) = z := read_true U ht hz
  rw [he,htwo] at hread
  rw [← hread]
  exact hd _ _
end IU.Model1636.Extension
