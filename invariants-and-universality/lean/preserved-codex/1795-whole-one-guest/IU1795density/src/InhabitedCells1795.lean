import PeriodReadback1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Density
open IU1795.Ordinary.Banach
open IU1795.Ordinary.Norm
open IU1795.Ordinary.Total
open IU1795.Ordinary.Linear
open IU1795.Ordinary.Scalar
open IU1795.Ordinary.Size
open IU1795.Ordinary.Cauchy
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

variable {U P A₁ I δ Z e o Q X : S.{u}}

variable {S₀ F₀ R₀ T₀ Z₀ δ₀ : S.{u}}

variable {L : Line V N X} {ops : Operations L} {R₁ : Rules c W N}
    {x₀ y₀ z₀ : Site W →₀ ℝ}
variable {k : ℕ} {r₁ r₂ : ℝ} {D₁ : Coordinates R₁ ops U}
variable {p Γ : S.{u}}

open scoped Classical
variable {T₁ ν mapping base test : S.{u}} {l : Digit.{u} k → S.{u}}

open Filter Topology
variable {α : Type (u+2)} [NormedAddCommGroup α] [NormedSpace ℝ α]
  {C₀ Y₀ B₀ : S.{u}}

open UniformSpace

variable {axes : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ)}
  {clk : Clock (segment M ℵ₀)} {code : ResultCode M V κ Rl}
  {L' : Line V clk X} {op : Operations L'} {R' : Rules c W clk}
  {D' : Coordinates R' op U}

theorem inhabitedCells (wr : WeightResult M V κ θ)
    (laws : Size.Laws M θ) (reg : Register M V θ (labels θ) R₀)
    (banked : TableBank H code clk (segment M θ) J I Z r bank)
    (idx : Cells axes I W) (c : Frame V m) : ∃ x, x ∈ W := by
  have mi := wr.prior.prior.donor
  have down := ordinalDown mi.minimum.omega
  have empty (x) : x ∉ clk.tick 0 := by
    rw [ticks down (N := clk) (.refl (clk.tick 0))]
    simp
  have fin : FiniteRows (clk.tick 0) :=
    ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun _ h => (empty _ h).elim⟩
  obtain ⟨a,ha,_⟩ := reg.total _ (laws.eight _ _
    (laws.seven _ fin (fun _ h => (empty _ h).elim)) (ordRep (clk.mem 0)))
  have ht := mi.cardinals θ (by simp)
  have ho := mi.cardinals ℵ₀ (by simp)
  obtain ⟨d,hd,u⟩ := separate c (c.down ho (clk.mem 2)) (fun x => ¬x.Equiv (clk.tick 0))
    (((var c).eq (con c (c.down ho (clk.mem 0)))).neg)
  have del : Deleted (clk.tick 2) (clk.tick 0) d :=
    ⟨fun _ => (u _).mp,fun _ h v => (u _).mpr ⟨h,v⟩⟩
  have rel : Relation c (fun _ y => y.Equiv a) :=
    fun _ y => y.eq (con c (c.down ht ha))
  obtain ⟨f,hf,fn,_⟩ := rel.graph hd ht (fun _ _ =>
    ⟨⟨_,ha,.refl _⟩,fun _ _ _ _ l r => l.trans r.symm⟩)
  have e := (axes.face _ _ _).mpr ⟨clk.mem 2,(clk.lt 0 2).mpr (by decide),hf,_,hd,del,fn⟩
  have h := (banked.candidates.arities _).mpr ⟨clk.mem 2,(clk.lt 1 2).mpr (by decide)⟩
  exact ⟨_,(idx.read _ _ _).mpr ⟨h,e,clk.mem 0⟩⟩

end IU1795.Ordinary.Density
end
