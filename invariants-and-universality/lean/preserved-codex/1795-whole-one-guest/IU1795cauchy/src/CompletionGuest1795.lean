import PrimeExponent1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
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

variable {U P A₁ I δ Z e o Q X : S.{u}} {α : Type (u+2)} [NormedAddCommGroup α]
open Filter Topology

variable (p : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α))

def Completed (V : S.{u}) (N : Clock O) (t : S.{u}) (n : ℕ) (old : Weight.Raw.{u}) :=
  ∃ X e a i o Z δ f,
    Images.MetricGuest V N (tuple X e a i o Z δ) δ Z ∧
    InternallyComplete V N X δ Z ∧ Killed (tuple X e a i o Z δ) n ∧
    Images.TopEmbedding V old (tuple X e a i o Z δ) f ∧ DenseGraph old.X X f N δ Z ∧
    Omitted V N t (tuple X e a i o Z δ)

theorem finish [CompleteSpace α] (c : Frame V m) (choice : InternalChoice V)
    (hq : OrderCode V N Q) (tp : Top p o)
    (om : Omitted V N t (tuple U e A₁ I o Z δ)) (n : ℕ) (kill : ∀ x ∈ U, n • p.val x = 0) :
    Completed V N t n (tuple U e A₁ I o Z δ) := by
  obtain ⟨C₀,⟨q⟩⟩ := sequences p c
  obtain ⟨X,⟨L⟩⟩ := classes p q c
  obtain ⟨P₀,E₀,A₀,I₀,Y,D₀,d₀,eq⟩ := model p q L c hq
  obtain ⟨o',td⟩ := topology d₀ c
  obtain ⟨f,hf,fn,r⟩ := constants p q L c
  have e := embedding p d₀ c tp td hf fn (by rw [eq]; exact r)
  exact ⟨X,E₀,A₀,I₀,o',Y,D₀,f,metricGuest d₀ c td,complete p q L d₀ c choice eq,
    killed d₀ n (by rw [eq]; exact liftExponent p q L n kill),e,
    density p q L d₀ eq fn r,omission c (sound p c tp) (sound d₀ c td) e om⟩

open UniformSpace

def ambient (p : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α)) :
    Evaluation V N U P e A₁ I Z δ (normAddGroupNorm (Completion α)) where
  omega := p.omega
  space := p.space
  square := p.square
  pairs := p.pairs
  unit := p.unit
  plus := p.plus
  sum := p.sum
  minus := p.minus
  neg := p.neg
  values := p.values
  distance := p.distance
  fn := p.fn
  val a := ↑(p.val a)
  same _ ha _ hb := (p.same _ ha _ hb).trans (Completion.coe_injective α).eq_iff.symm
  zero := by rw [p.zero,Completion.coe_zero]
  addition a b d u := by rw [p.addition _ _ _ u,Completion.coe_add]
  inverse a b u := by rw [p.inverse _ _ u,Completion.coe_neg]
  compare a b d u := by
    change Strict N d ‖(↑(p.val a) : Completion α) - ↑(p.val b)‖
    rw [← Completion.coe_sub,Completion.norm_coe]
    exact p.compare _ _ _ u

theorem killedAmbient {n : ℕ} (h : ∀ x ∈ U, n • p.val x = 0) :
    ∀ x ∈ U, n • (ambient p).val x = 0 := by
  intro x hx
  have eq (k : ℕ) : k • (ambient p).val x = (↑(k • p.val x) : Completion α) := by
    induction k with
    | zero => rw [zero_smul,zero_smul,Completion.coe_zero]
    | succ k ih => rw [succ_nsmul,succ_nsmul,ih,Completion.coe_add]; rfl
  rw [eq,h _ hx,Completion.coe_zero]

end IU1795.Ordinary.Cauchy
end
