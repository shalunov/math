import S852Matching
open IU16410 IU823FO IU821FO IU852FO Classical
open IU851 (UnitValue Adds BorelProb Fair C mem_cup mem_compl mem_meet mem_pre)
noncomputable section
namespace IU852FO.Sampler
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3900
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M} {f g : Γ → M.obj}
local infixl:70 " ⊗ " => prod
local infixl:65 " ⊞ " => plus
variable {X Y Z T μ coin : M.obj} {a b c d e n m k : N M}

def ones (M : Model.{u}) := tape (M:=M) (fun _ => 1)
theorem ones_num (M : Model.{u}) (n : N M) :
    S (num (ones M) n) = pow n := by
  apply D.ind (r:=fun j => S (num (ones M) j) = pow j) _ _ _ n
  · let u := Num.norm (V.root M)
    exact (numD (RV.const _) u).s.eq (stretchD (Num.const _) u)
  · rw [num0,pow0]; rfl
  intro j p
  have e : bit (ones M) j = 1 := by
    rw [ones,(inside_const 1).bit_tape]; simp
  rw [numS,e,powS,←p,evS,show (1:N M) = S 0 from rfl,ps,p0]

theorem last_singleton (q : Fair M coin) :
    ∃ E, IU851.Borel M E ∧ read M coin E = M.empty ∧
      ∀ r : Real M, M.mem r.v E ↔ r = ones M := by
  obtain ⟨u,v,w⟩ := end_null q
  refine ⟨_,u,v,fun r => (w r).trans ⟨?_,?_⟩⟩
  · intro h
    exact Real.by_bit fun i => (num_eq (r:=r) (t:=ones M) (S i)).mp
      (injS ((h _).trans (ones_num M _).symm)) i (next i)
  · rintro rfl; exact ones_num M

/-- A single internal graph, chosen before the fair law. Its
inverse-image identity holds simultaneously for every Borel event. -/
theorem sampler_graph (M : Model.{u}) (μ : M.obj) (p : BorelProb M μ) :
    ∃ s : M.obj, Realizes M μ s ∧
      (∀ r a : Real M, ∀ n, Cyl (view M (read M s r.v)) n = Cyl a n ↔
        Test M μ r n (S (num a n)) ∧ ¬ Test M μ r n (num a n)) ∧
      ∀ coin, Fair M coin → Samples M coin μ s := by
  obtain ⟨s,u⟩ := graph M μ
  exact ⟨s,u,fun r a n => by rw [u.2,view_eq]; exact atom_interval p a r n,
    fun _ q => sample p q u⟩
end IU852FO.Sampler
