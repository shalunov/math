import BankRules1795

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

/-- The ambient map only evaluates existing edges. The four graph objects
and both the carrier and its square are required to belong to V. -/
structure Evaluation (V : S.{u}) (N : Clock O) (U P e A₁ I Z δ : S.{u})
    {α : Type (u+2)} [AddCommGroup α] (μ : AddGroupNorm α) where
  omega : O ∈ V
  space : U ∈ V
  square : P ∈ V
  pairs : squareSet U P
  unit : e ∈ U
  plus : A₁ ∈ V
  sum : SetFunction P U A₁
  minus : I ∈ V
  neg : SetFunction U U I
  values : Z ∈ V
  distance : δ ∈ V
  fn : SetFunction P Z δ
  val : S.{u} → α
  same : ∀ a ∈ U, ∀ b ∈ U, a.Equiv b ↔ val a = val b
  zero : val e = 0
  addition : ∀ a b d, pairSet (pairSet a b) d ∈ A₁ → val d = val a + val b
  inverse : ∀ a b, pairSet a b ∈ I → val b = -val a
  compare : ∀ a b d, pairSet (pairSet a b) d ∈ δ → Strict N d (μ (val a - val b))

variable (L : Rules c W N)
variable {F : Type} [AddCommGroup F] [DecidableEq F] {k : ℕ} {p : Fin k → ℕ × ℕ}
  {u₀ : Site W →₀ F} {l : Finset (Site W)}
open IU179.Packing
variable [Fintype F] [One F] {Q Z δ : S.{u}} {x₀ y₀ z₀ : Site W →₀ F}

def packingNorm : AddGroupNorm (Site W →₀ F) :=
  groupNorm (allowed L) 1 (rate L) 4 (allowedOne L) (fee_pos L) (by norm_num)

theorem evaluateSpace (q : Space V W N F U₀ E₀ P₀ A₀ D₀ I₀)
    (d : Distance L F U₀ P₀ Z δ) :
    ∃ m : Evaluation V N U₀ P₀ (N.tick 0) A₀ I₀ Z δ (packingNorm (F := F) L),
      ∀ a ∈ U₀, Reads N a (m.val a) := by
  classical
  obtain ⟨hu,space,hz,z,_,_,_,hp,sq,ha,plus,_,diff,hi,inv⟩ := q
  have ok (v) (hv : v ∈ U₀) := ((space v).mp hv).2
  have chooseV (a : S.{u}) : ∃ x : Site W →₀ F, a ∈ U₀ → Reads N a x := by
    by_cases h : a ∈ U₀
    · obtain ⟨x,t⟩ := readSparse L.down (ok _ h)
      exact ⟨x,fun _ => t⟩
    exact ⟨0,fun p => (h p).elim⟩
  choose val read using chooseV
  have det (a) (h : a ∈ U₀) (x : Site W →₀ F) (r : Reads N a x) : val a = x :=
    (readEq L.down (ok _ h) (ok _ h) (read a h) r).mp (.refl _)
  have zero := det _ hz 0 (fun i => z (rep i))
  refine ⟨⟨L.omega,hu,hp,sq,hz,ha,plus.1,hi,inv.1,d.values,d.graph,d.fn,val,
    fun _ x _ y => readEq L.down (ok _ x) (ok _ y) (read _ x) (read _ y),
    zero,?_,?_,?_⟩,read⟩
  · intro a b t e
    obtain ⟨h,ht⟩ := typed plus.1 e
    obtain ⟨x,y⟩ := (prodPair sq).mp h
    have u := (onPair (W := W) N (fun x y : F => x+y) x y).mp ((plus.2 _ h _ ht).mp e)
    exact det _ ht _ (applyRead u (read _ x) (read _ y) _ (fun _ => rfl))
  · intro a b e
    obtain ⟨x,y⟩ := typed inv.1 e
    have h := (inv.2 _ x _ y).mp e
    have u := (onPair (W := W) N (fun x y : F => x-y) hz x).mp
      ((diff.2 _ ((prodPair sq).mpr ⟨hz,x⟩) _ y).mp h)
    exact det _ y _ (applyRead u (read _ hz) (read _ x) _ (fun i => by simp [zero]))
  intro a b t e
  obtain ⟨x,y⟩ := (prodPair sq).mp (typed d.fn e).1
  exact d.read _ x _ y _ e _ _ (read _ x) (read _ y)

end IU1795.Ordinary.Fourth
end
