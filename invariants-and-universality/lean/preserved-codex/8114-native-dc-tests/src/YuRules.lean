import YuCount

/-! An internal finite certificate is a numerical mask of configurations
(program, input, value). Instructions inspect only the oracle and other
marked configurations. The primitive-recursion back edge reduces its
counter. The search rule checks every smaller argument. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}
namespace Finite
variable {X : Real M} {r s t e i₀ y₀ : N M}

def Row (t e i y : N M) := Mask t (cp e (cp i y))

def Rule (x : Real M) (t e i y : N M) : Prop :=
  let a := lo (hi e)
  let b := lo (hi (hi e))
  let c := hi (hi (hi e))
  if lo e = 0 then (y = bit x i) else
  if pred (lo e) = 0 then (y = i) else
  if pred (pred (lo e)) = 0 then (y = a) else
  if pred (pred (pred (lo e))) = 0 then (∃ z, Row t a i z ∧ y = S z) else
  if pred (pred (pred (pred (lo e)))) = 0 then (∃ z, Row t a i z ∧ y = lo z) else
  if pred (pred (pred (pred (pred (lo e))))) = 0 then (∃ z, Row t a i z ∧ y = hi z) else
  if pred (pred (pred (pred (pred (pred (lo e)))))) = 0 then (∃ z, Row t b i z ∧ Row t a z y) else
  if pred (pred (pred (pred (pred (pred (pred (lo e))))))) = 0 then (∃ z, Row t a i z ∧ ∃ w, Row t b i w ∧ y = cp z w) else
  if pred (pred (pred (pred (pred (pred (pred (pred (lo e)))))))) = 0 then (if hi i = 0 then Row t a (lo i) y else
      ∃ z, Row t e (cp (lo i) (pred (hi i))) z ∧
        Row t b (cp (lo i) (cp (pred (hi i)) z)) y) else
  if pred (pred (pred (pred (pred (pred (pred (pred (pred (lo e))))))))) = 0 then (Row t a (cp i y) 0 ∧ ∀ j, j < y → ∃ z, Row t a (cp i j) z ∧ z ≠ 0) else
  ∃ z, Row t a i z ∧ (if z = 0 then Row t b i y else Row t c i y)

def Verified (x : Real M) (t : N M) :=
  ∀ e i y, Row t e i y → Rule x t e i y
def Out (x : Real M) (e i y : N M) :=
  ∃ t, Verified x t ∧ Row t e i y
def Contains (s t : N M) := ∀ e i y, Row s e i y → Row t e i y

def ask (M : Model.{u}) : N M := cp (0) (cp 0 (cp 0 0))
def arg (M : Model.{u}) : N M := cp (S (0)) (cp 0 (cp 0 0))
def const (a : N M) : N M := cp (S (S (0))) (cp a (cp 0 0))
def incr (a : N M) : N M := cp (S (S (S (0)))) (cp a (cp 0 0))
def projL (a : N M) : N M := cp (S (S (S (S (0))))) (cp a (cp 0 0))
def projR (a : N M) : N M := cp (S (S (S (S (S (0)))))) (cp a (cp 0 0))
def comp (a b : N M) : N M := cp (S (S (S (S (S (S (0))))))) (cp a (cp b 0))
def pair (a b : N M) : N M := cp (S (S (S (S (S (S (S (0)))))))) (cp a (cp b 0))
def prec (a b : N M) : N M := cp (S (S (S (S (S (S (S (S (0))))))))) (cp a (cp b 0))
def search (a : N M) : N M := cp (S (S (S (S (S (S (S (S (S (0)))))))))) (cp a (cp 0 0))
def branch (a b c : N M) : N M := cp (S (S (S (S (S (S (S (S (S (S (0))))))))))) (cp a (cp b c))

theorem rule_ask (x : Real M) (t i y : N M) :
    Rule x t (ask M) i y ↔
      y = bit x i := by
  simp [Rule,ask]

theorem rule_arg (x : Real M) (t i y : N M) :
    Rule x t (arg M) i y ↔
      y = i := by
  simp [Rule,arg,sn]

theorem rule_const (x : Real M) (t a i y : N M) :
    Rule x t (const a) i y ↔
      y = a := by
  simp [Rule,const,sn]

theorem rule_incr (x : Real M) (t a i y : N M) :
    Rule x t (incr a) i y ↔
      ∃ z, Row t a i z ∧ y = S z := by
  simp [Rule,incr,sn]

theorem rule_projL (x : Real M) (t a i y : N M) :
    Rule x t (projL a) i y ↔
      ∃ z, Row t a i z ∧ y = lo z := by
  simp [Rule,projL,sn]

theorem rule_projR (x : Real M) (t a i y : N M) :
    Rule x t (projR a) i y ↔
      ∃ z, Row t a i z ∧ y = hi z := by
  simp [Rule,projR,sn]

theorem rule_comp (x : Real M) (t a b i y : N M) :
    Rule x t (comp a b) i y ↔
      ∃ z, Row t b i z ∧ Row t a z y := by
  simp [Rule,comp,sn]

theorem rule_pair (x : Real M) (t a b i y : N M) :
    Rule x t (pair a b) i y ↔
      ∃ z, Row t a i z ∧ ∃ w, Row t b i w ∧ y = cp z w := by
  simp [Rule,pair,sn]

theorem rule_prec (x : Real M) (t a b i y : N M) :
    Rule x t (prec a b) i y ↔
      if hi i = 0 then Row t a (lo i) y else
      ∃ z, Row t (prec a b) (cp (lo i) (pred (hi i))) z ∧
        Row t b (cp (lo i) (cp (pred (hi i)) z)) y := by
  simp [Rule,prec,sn]

theorem rule_search (x : Real M) (t a i y : N M) :
    Rule x t (search a) i y ↔
      Row t a (cp i y) 0 ∧ ∀ j, j < y → ∃ z, Row t a (cp i j) z ∧ z ≠ 0 := by
  simp [Rule,search,sn]

theorem rule_branch (x : Real M) (t a b c i y : N M) :
    Rule x t (branch a b c) i y ↔
      ∃ z, Row t a i z ∧ (if z = 0 then Row t b i y else Row t c i y) := by
  simp [Rule,branch,sn]

theorem rule_mono (l : Contains s t) (h : Rule X s e i₀ y₀) : Rule X t e i₀ y₀ := by
  unfold Rule at *
  dsimp only at *
  by_cases hn0 : lo e = 0
  · rw [ite_eq_left hn0] at h ⊢
    exact h
  rw [ite_eq_right hn0] at h ⊢
  by_cases hn1 : pred (lo e) = 0
  · rw [ite_eq_left hn1] at h ⊢
    exact h
  rw [ite_eq_right hn1] at h ⊢
  by_cases hn2 : pred (pred (lo e)) = 0
  · rw [ite_eq_left hn2] at h ⊢
    exact h
  rw [ite_eq_right hn2] at h ⊢
  by_cases hn3 : pred (pred (pred (lo e))) = 0
  · rw [ite_eq_left hn3] at h ⊢
    exact ⟨_,l _ _ _ h.choose_spec.1,h.choose_spec.2⟩
  rw [ite_eq_right hn3] at h ⊢
  by_cases hn4 : pred (pred (pred (pred (lo e)))) = 0
  · rw [ite_eq_left hn4] at h ⊢
    exact ⟨_,l _ _ _ h.choose_spec.1,h.choose_spec.2⟩
  rw [ite_eq_right hn4] at h ⊢
  by_cases hn5 : pred (pred (pred (pred (pred (lo e))))) = 0
  · rw [ite_eq_left hn5] at h ⊢
    exact ⟨_,l _ _ _ h.choose_spec.1,h.choose_spec.2⟩
  rw [ite_eq_right hn5] at h ⊢
  by_cases hn6 : pred (pred (pred (pred (pred (pred (lo e)))))) = 0
  · rw [ite_eq_left hn6] at h ⊢
    exact ⟨_,l _ _ _ h.choose_spec.1,l _ _ _ h.choose_spec.2⟩
  rw [ite_eq_right hn6] at h ⊢
  by_cases hn7 : pred (pred (pred (pred (pred (pred (pred (lo e))))))) = 0
  · rw [ite_eq_left hn7] at h ⊢
    obtain ⟨z,p,w,q,v⟩ := h
    exact ⟨_,l _ _ _ p,_,l _ _ _ q,v⟩
  rw [ite_eq_right hn7] at h ⊢
  by_cases hn8 : pred (pred (pred (pred (pred (pred (pred (pred (lo e)))))))) = 0
  · rw [ite_eq_left hn8] at h ⊢
    by_cases hz : hi i₀ = 0
    · rw [ite_eq_left hz] at h ⊢
      exact l _ _ _ h
    rw [ite_eq_right hz] at h ⊢
    obtain ⟨z,p,q⟩ := h
    exact ⟨_,l _ _ _ p,l _ _ _ q⟩
  rw [ite_eq_right hn8] at h ⊢
  by_cases hn9 : pred (pred (pred (pred (pred (pred (pred (pred (pred (lo e))))))))) = 0
  · rw [ite_eq_left hn9] at h ⊢
    refine ⟨l _ _ _ h.1,fun j v => ?_⟩
    obtain ⟨z,p,q⟩ := h.2 j v
    exact ⟨_,l _ _ _ p,q⟩
  rw [ite_eq_right hn9] at h ⊢
  obtain ⟨z,p,q⟩ := h
  refine ⟨z,l _ _ _ p,?_⟩
  split
  · rename_i hz
    rw [ite_eq_left hz] at q
    exact l _ _ _ q
  rename_i hz
  rw [ite_eq_right hz] at q
  exact l _ _ _ q

end Finite
end IU8114
