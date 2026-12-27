import IU222DirectionalProfiles
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Directions
open IU863.Labels.Walsh (toggleBit toggled toggleD)
set_option maxHeartbeats 8000000
variable {d n i j p q k b : N M} {s t r u v w x C E : Real M} {G : M.obj}
    {R : Real M → Real M → Prop} {F : Real M → N M → N M → Prop}


variable {T : N M → Real M → N M} {f g : Fn M} {a z : N M}

def Expense (k : N M) (f : Fn M) (G : M.obj) (n : N M) (E : Real M)
    (T : N M → Real M → N M) (b d : N M) (r : Real M) (c u z : N M) :=
  ∀ i, i < n → ∀ v, Nonzero d v →
    (∀ p q, p < d → q < d → ∀ e, e = 0 ∨ e = 1 →
      tally (price k f G E n T b d (commandAt b d p q e) z i v (turn p q v)) u r ≤
        weighted c (square z)) ∧
    ∀ w, Level b w →
      tally (price k f G E n T b d (commandAt b 0 0 0 w) z i v v) u r ≤ weighted c (square z)

theorem commands (b d : N M) :
    ∃ L, (∀ p q, p < d → q < d → ∀ e, e = 0 ∨ e = 1 → commandAt b d p q e < L) ∧
      ∀ w, Level b w → commandAt b 0 0 0 w < L := by
  obtain ⟨a,l⟩ := level_count b
  obtain ⟨m,h⟩ := finite_bound (fnVal M a) (pow b)
  let A := cp b (cp d (cp d (cp d (S 1))))
  let B := commandAt b 0 0 0 (S m)
  refine ⟨plus A B,fun p q y u e v => tll ?_ (leP _ _),fun w t => tll ?_ (leQ _ _)⟩
  · have ne : e < S 1 := ltS.mpr (by rcases v with rfl|rfl; exact zle _; exact refl _)
    exact cp_lt (strictR _ (cp_lt (strictR _ (cp_lt
      (llt (monoL _ (.inr y)) (strictR _ (cp_lt (llt (monoL _ (.inr u)) (strictR _ ne)))))))))
  obtain ⟨i,g,rfl⟩ := (l.2 w).mp t
  exact cp_lt (strictR _ (cp_lt (strictR _ (cp_lt (strictR _ (cp_lt
    (strictR _ (ltS.mpr (h i g)))))))))

theorem expense_of_uniform (h : Chart k f) (l : n ≤ pow k)
    (t : Indices M T) (y : Chart d g) {L c u m : N M}
    (s : UniformMotion k f G n E T b d g r L c u m)
    (e : ∀ p q, p < d → q < d → ∀ a, a = 0 ∨ a = 1 → commandAt b d p q a < L)
    (x : ∀ w, Level b w → commandAt b 0 0 0 w < L) (v : m ≤ z) :
    Expense k f G n E T b d r c u z := by
  intro i p a _
  constructor
  · intro j q w g u₀ b₀
    have l₀ := shear_motion w g b u₀ a
    exact ll (price_budget h (tll p l) l₀ y G E n t z u r)
      (s z v i p _ (e j q w g u₀ b₀) l₀.1)
  intro w f
  have l₀ := edit_motion b d b w a
  exact ll (price_budget h (tll p l) l₀ y G E n t z u r)
    (s z v i p _ (x w f) l₀.1)

def JointExpense (k : N M) (f : Fn M) (G : M.obj) (n : N M) (E : Real M)
    (T : N M → Real M → N M) (d : N M) (r : Real M) :=
  ∃ c, ∀ u, ∃ m, ∀ z, m ≤ z →
    Expense k f G n E T 0 d r c u z ∧
    Expense k f G n E T 0 (twice d) r c u z ∧ Expense k f G n E T d (twice d) r c u z

theorem joint_expense (h : Chart k f) (l : n ≤ pow k) (t : Indices M T) (y : Chart d g)
    {p : Fn M} (w : Chart (twice d) p) (s : SharedScales k f G n E T d g p r) :
    JointExpense k f G n E T d r := by
  obtain ⟨A,i,a⟩ := commands 0 d
  obtain ⟨B,j,b⟩ := commands 0 (twice d)
  obtain ⟨C,k₁,c⟩ := commands d (twice d)
  obtain ⟨v,m⟩ := s (plus A (plus B C))
  refine ⟨v,fun u => ?_⟩
  obtain ⟨z,f,g₁,p₁⟩ := m u
  refine ⟨z,fun q e => ?_⟩
  have e₁ : A ≤ plus A (plus B C) := leP _ _
  have e₂ : B ≤ plus A (plus B C) := ll (leP _ _) (leQ _ _)
  have e₃ : C ≤ plus A (plus B C) := ll (leQ _ _) (leQ _ _)
  exact ⟨expense_of_uniform h l t y f (fun _ _ u v _ x => tll (i _ _ u v _ x) e₁)
      (fun _ x => tll (a _ x) e₁) e,
    expense_of_uniform h l t w g₁ (fun _ _ u v _ x => tll (j _ _ u v _ x) e₂)
      (fun _ x => tll (b _ x) e₂) e,
    expense_of_uniform h l t w p₁ (fun _ _ u v _ x => tll (k₁ _ _ u v _ x) e₃)
      (fun _ x => tll (c _ x) e₃) e⟩

end Directions
end IU222FO.Decode
