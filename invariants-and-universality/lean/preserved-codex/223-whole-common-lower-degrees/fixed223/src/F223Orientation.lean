import F223Cuts
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
open IU225.PackedProgram IU225.FiniteCert
variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}
variable {T U : N M}
variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}
variable {P R : Real M → Prop}

/-- A finite frequency is specified by the positions of the ones of
an actual word. They may lie in any number of rows and columns. -/
def On (n w i : N M) := i < n ∧ bit (unword w) i = 1

def Top (n w i : N M) := On n w i ∧ ∀ j, On n w j → hi j ≤ hi i
def summit (n w : N M) := minim (Top n w)

theorem onD {i j : Γ → N M} (n : N M) (e : Num A i) (g : Num A j) :
    D A (fun a => On n (i a) (j a)) :=
  (g.lt (Num.const _)).and ((bitD (unwordD e) g).eq (Num.const _))

theorem topD {i j : Γ → N M} (n : N M) (e : Num A i) (g : Num A j) :
    D A (fun a => Top n (i a) (j a)) := by
  apply (onD n e g).and
  apply D.allN
  let k := Num.norm (V.last A)
  exact (onD n e.up k).imp (k.hi.le g.up.hi)

theorem summitD {i : Γ → N M} (n : N M) (e : Num A i) :
    Num A (fun a => summit n (i a)) :=
  minD (P:=fun a => Top n (i a)) (topD n e.up (Num.norm (V.last _)))

theorem top_found (e : ∃ i, On n w i) : Top n w (summit n w) := by
  let P := fun k => ∀ i, On n w i → hi i ≤ k
  have d : LocalPred M P := by
    intro Γ A i b
    apply D.allN
    let k := Num.norm (V.last A)
    exact (onD n (Num.const w) k).imp (k.hi.le b.up)
  have u : P n := fun i g => ll (hi_le_input i) (.inr g.1)
  have a := min_spec d ⟨_,u⟩
  have h : ∃ i, On n w i ∧ hi i = minim P := by
    apply byContradiction
    intro bad
    have v (i) (g : On n w i) : hi i < minim P :=
      (a.1 i g).resolve_left (fun t => bad ⟨i,g,t⟩)
    obtain ⟨i,k⟩ := e
    rcases casesN (minim P) with z|⟨j,z⟩
    · exact lt0 _ (z ▸ v i k)
    exact a.2 j (by rw [z]; exact next _) (fun b t =>
      ltS.mp (by rw [←z]; exact v b t))
  obtain ⟨i,l,g⟩ := h
  exact (min_spec (P:=Top n w) (fun j => topD n (Num.const _) j)
    ⟨i,l,fun j r => by rw [g]; exact a.1 j r⟩).1

def Takes (n w a : N M) := Tip a (hi (summit n w))

def Carries (n a w v : N M) := ∀ i, On n w i ↔ On n v (jump a i)

theorem carries_reverse (e : Carries n a₀ w b) (i : N M) :
    On n b i ↔ On n w (backJump a₀ i) := by
  rw [e,(jump_inverses _ _).2]

theorem takesD {i j : Γ → N M} (n : N M) (e : Num A i) (g : Num A j) :
    D A (fun a => Takes n (i a) (j a)) := by
  have c := (summitD n e).hi
  exact (c.eq (Num.const _)).neg.and (c.pred.hi.eq g)

theorem orient (p : ∃ i, On n w i) (e : Carries n a₀ w b) :
    Takes n w a₀ ∨ Takes n b a₀ := by
  obtain ⟨i,u⟩ := p
  have x := top_found ⟨i,u⟩
  have y := top_found ⟨_,(e _).mp u⟩
  apply or_iff_not_imp_left.mpr
  intro left
  have j := y.2 _ ((e _).mp x.1)
  rw [jump,hi_cp] at j
  have k := x.2 _ ((carries_reverse e _).mp y.1)
  rw [backJump,hi_cp] at k
  exact byContradiction fun right =>
    ir _ (trans (tll (grows left) j) (tll (grows right) k))

theorem on_ext (p : Level n w) (q : Level n b) (e : ∀ i, On n w i ↔ On n b i) :
    w = b := by
  apply lev_agree p q
  intro j l
  rcases bit_cases (unword w) j with z|z
  · rcases bit_cases (unword b) j with y|y
    · exact z.trans y.symm
    exact (nz (((e j).mpr ⟨l,y⟩).2.symm.trans z)).elim
  exact z.trans ((e j).mp ⟨l,z⟩).2.symm

theorem carries_unique (p : Level n w) (q : Level n b)
    (h : Carries n a₀ l w) (g : Carries n a₀ l b) : w = b :=
  on_ext p q (fun i => (carries_reverse h i).trans (carries_reverse g i).symm)

theorem carries_injective (p : Level n w) (q : Level n b)
    (h : Carries n a₀ w l) (g : Carries n a₀ b l) : w = b :=
  on_ext p q (fun i => (h i).trans (g i).symm)

end IU223FO.Fixed
