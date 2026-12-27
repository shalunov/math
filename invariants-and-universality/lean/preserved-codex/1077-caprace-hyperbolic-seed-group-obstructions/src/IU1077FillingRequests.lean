import IU1077InitialFilling
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Development Function Subgroup Set

/-- These failures concern a single finite ball in the original
alphabet at an attained quotient. The prime-order invariant is a
choice of strategy, stronger than the final quasi-finiteness target. -/
def PowerStop (L : Stage) (n : ℕ) (g : Seed) : Prop :=
  ¬ IsOfFinOrder (L.π g) ∧ ∀ (w : Seed) (b : ℕ),
    (∃ k : ℕ, 0 < k ∧ (L.π g)^k ∈ zpowers (L.π w)) →
      ¬ (Eligible (power L g w b) ∧ keeps L (power L g w b) (seedWords.ball n))

def ForceStop (L : Stage) (n : ℕ) (H : Subgroup Seed) : Prop :=
  H.FG ∧ ¬ elementary L H ∧ H.map L.π ≠ ⊤ ∧
    ∀ a : seedWords.S → H, ¬ (Eligible (force L H a) ∧ keeps L (force L H a) (seedWords.ball n))

def Stops := ∃ L : Stage, Reached L ∧ ∃ n : ℕ,
  (∃ g : Seed, PowerStop L n g) ∨ (∃ H : Subgroup Seed, ForceStop L n H)

abbrev Request := Seed ⊕ List Seed
def genList (l : List Seed) := closure {g | g ∈ l}
def answered (L : Stage) : Request → Prop
  | .inl g => IsOfFinOrder (L.π g)
  | .inr l => elementary L (genList l) ∨ (genList l).map L.π = ⊤

def Taken (L : Stage) (r : Request) (M : Stage) :=
  (answered L r ∧ M = L) ∨
  (¬ answered L r ∧ match r with
    | .inl g => ∃ w b, (∃ k : ℕ, 0 < k ∧ (L.π g)^k ∈ zpowers (L.π w)) ∧
        M = power L g w b
    | .inr l => ∃ a, M = force L (genList l) a)

theorem answer (ns : ¬ Stops) {L : Stage} (h : Reached L)
    (F : Set Seed) (hf : F.Finite) (r : Request) :
    ∃ M : Stage, Reached M ∧ L.N ≤ M.N ∧ keeps L M F ∧ answered M r ∧ Taken L r M := by
  by_cases a : answered L r
  · exact ⟨L,h,le_rfl,fun _ _ _ _ e => e,a,Or.inl ⟨a,rfl⟩⟩
  obtain ⟨n,_,hn⟩ := seedWords.finite_request hf 0
  have sub (M) (hk : keeps L M (seedWords.ball n)) : keeps L M F :=
    fun x hx y hy => hk x (hn hx) y (hn hy)
  rcases r with g|l
  · change ¬ IsOfFinOrder (L.π g) at a
    have ex : ∃ (w : Seed) (b : ℕ), (∃ k : ℕ, 0 < k ∧ (L.π g)^k ∈ zpowers (L.π w)) ∧
        Eligible (power L g w b) ∧ keeps L (power L g w b) (seedWords.ball n) := by
      by_contra bad
      exact ns ⟨L,h,n,.inl ⟨g,a,fun w b hw z => bad ⟨w,b,hw,z⟩⟩⟩
    obtain ⟨w,b,hk,he,hp⟩ := ex
    exact ⟨_,.odd h a hk he,L.le_add _,sub _ hp,
      L.odd_torsion g w (2*b+1) (Nat.succ_pos _) (fun _ => hk),Or.inr ⟨a,w,b,hk,rfl⟩⟩
  let H := genList l
  have fg : H.FG := (Subgroup.fg_iff _).mpr ⟨_,rfl,l.finite_toSet⟩
  have he : ¬ elementary L H := fun z => a (Or.inl z)
  have ne : H.map L.π ≠ ⊤ := fun z => a (Or.inr z)
  have ex : ∃ u : seedWords.S → H,
      Eligible (force L H u) ∧ keeps L (force L H u) (seedWords.ball n) := by
    by_contra bad
    exact ns ⟨L,h,n,.inr ⟨H,fg,he,ne,fun u hu => bad ⟨u,hu⟩⟩⟩
  obtain ⟨u,hg,hk⟩ := ex
  exact ⟨_,.even h fg he hg,L.le_add _,sub _ hk,Or.inr (L.force_image seedWords H u),Or.inr ⟨a,u,rfl⟩⟩

def task (e : ℕ → Seed) (l : ℕ → List Seed) (n : ℕ) : Request :=
  if n%2 = 0 then .inl (e (n/2)) else .inr (l (n/2))

theorem run_tasks {e : ℕ → Seed} {l : ℕ → List Seed}
    (he : Surjective e) (hl : Surjective l) : Surjective (task e l) := by
  rintro (x|y)
  · obtain ⟨n,rfl⟩ := he x
    exact ⟨2*n,by rw [task,ite_eq_left (by omega),show 2*n/2 = n by omega]⟩
  obtain ⟨n,rfl⟩ := hl y
  exact ⟨2*n+1,by rw [task,ite_eq_right (by omega),show (2*n+1)/2 = n by omega]⟩

end
end IU1077.Cap.Filling
