import PairLaw224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
variable {E o y F : M.obj}
variable {i j k : M.obj} {x : Real M}

def LocalLaw (M : Model.{u}) (I a J b y : M.obj) :=
  ∀ j, M.mem j J →
    (∀ k, M.mem k J → j ≠ k → read M y j ≠ read M y k ∧
      ∀ x, Cone M x (read M y k) → Cone M x (read M y j) → Common M b j x) ∧
    ∀ i, M.mem i I → Cone M (IU222FO.row M a i) (read M y j) → Common M b j (IU222FO.row M a i)

theorem localD (I a J b : M.obj) : D (base M) (LocalLaw M I a J b) := by
  unfold LocalLaw Common single X IU222FO.row; cone224

theorem cone_deg {x y : Real M} (c : Cone M x (degree y)) : TLe x y := by
  obtain ⟨z,h,p⟩ := c
  exact p.trans ((degree_eq _ _).mp h).1

theorem regular_target (m : FairFacts M) (ci : CountableIn M I) (cj : CountableIn M J)
    (a b : M.obj) : Typical M J (fun r => LocalLaw M I a J b (draw M J b r)) := by
  unfold LocalLaw
  apply m.simultaneous cj cj
  · unfold Common single X IU222FO.row; cone224
  intro j hj
  apply typical_pair
  · apply m.simultaneous cj cj
    · unfold Common single X IU222FO.row; cone224
    intro k hk
    by_cases e : j = k
    · exact typical_all fun _ _ h => (h e).elim
    apply (pair_law m cj b hj hk e).imp
    intro r _ h _
    rw [array_read (drawn _ _ _ _) hj,array_read (drawn _ _ _ _) hk]
    exact ⟨h.1,fun x v w => h.2 x (cone_deg v) (cone_deg w)⟩
  apply m.simultaneous cj ci
  · unfold Common single X IU222FO.row; cone224
  intro i _
  apply (fixed_law m cj b hj (IU222FO.row M a i)).imp
  intro r _ h
  rw [array_read (drawn _ _ _ _) hj]
  exact fun w => h (cone_deg w)

def Avoids (M : Model.{u}) (I a J b r : M.obj) :=
  ∀ i, M.mem i I → ∀ j, M.mem j J → ¬Common M b j (X M a r i)

theorem regular_source (ad : AD M) (ci : CountableIn M I) (cj : CountableIn M J)
    (a b : M.obj) : Typical M I (Avoids M I a J b) := by
  unfold Avoids
  apply simultaneous_of_ad ad ci ci
  · unfold Common single X IU222FO.row; cone224
  intro i hi
  apply simultaneous_of_ad ad ci cj
  · unfold Common single X IU222FO.row; cone224
  exact fun j _ => swap_avoid ad ci hi a b j

def mark (M : Model.{u}) (I a r y j : M.obj) := support M I a r (read M y j)

def Separated (M : Model.{u}) (I a J b r y : M.obj) :=
  ∀ j, M.mem j J →
    (∀ k, M.mem k J → j ≠ k → read M y j ≠ read M y k ∧
      ∀ i, M.mem i (mark M I a r y j) → ¬M.mem i (mark M I a r y k)) ∧
    ∀ i, M.mem i (mark M I a r y j) → Common M b j (IU222FO.row M a i)

theorem separate (h : LocalLaw M I a J b y) (a₀ : Avoids M I a J b r) :
    Separated M I a J b r y := by
  intro j hj
  constructor
  · intro k hk ne
    obtain ⟨d,w⟩ := (h j hj).1 k hk ne
    refine ⟨d,fun i u v => ?_⟩
    obtain ⟨hi,e⟩ := (support_spec M I a r (read M y j) i).mp u
    exact a₀ i hi j hj (w _ ((support_spec M I a r (read M y k) i).mp v).2 e)
  intro i u
  obtain ⟨hi,x,q,s⟩ := (support_spec M I a r (read M y j) i).mp u
  exact (h j hj).2 i hi ⟨x,q,(join_l _ _).trans s⟩

end Joined224
