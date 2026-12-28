import IU1712Limit
/-! Pointwise pairing of the continuum from the two separate internal successor computations on one ground. No ambient cardinal labels. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2800000
noncomputable section
universe u
namespace IU1712.Stock
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code IU1712.Join
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  {J I : Type u} {K L X Y : ZFSet.{u}} {r v : Cardinal.{u}} {l : Levels r} {m : Arrow}
local notation "Alg" => PosetRO P
local notation "Vtx" => DeltaCount.Stage r
local notation "Matrix" => BooleanSimpleGraph Alg Vtx
local notation "Base" => ord r.ord
local notation "lab" => atOrd r.ord
local notation "Ext" => extension S.forcing G
local notation "Raw" => Relative.Code S.forcing
local notation "pc" => S.code.carrier
local notation "pt" => S.code.tag
variable (b : GroundZF S.M) (ac : OrdinalChoice S.M) (g : Generic S.forcing G)

variable {M D V R T Z : ZFSet.{u}} {U W : InternalForcing M}
  {A : Set U.Conditions} {B : Set W.Conditions}

theorem compareNext (height : Height M)
    (a : Preserves M (extension U A)) (c : Preserves M (extension W B))
    (ht : T ∈ extension U A) (hz : Z ∈ extension W B)
    (e : Next (extension U A) R T) (f : Next (extension W B) R Z) : T = Z :=
  sameNext ((a.next U.down (no_new_ordinals height ht e.2.1.1)).mpr e)
    ((c.next W.down (no_new_ordinals height hz f.2.1.1)).mpr f)

/-- The two continuations can have different sets of subsets. This compares
only their actual internal initial ordinals, at each infinite cardinal of either model. -/
theorem pairedPower (b : GroundZF M) (height : Height M) (g₀ : Generic U A) (g₁ : Generic W B)
    (a : Preserves M (extension U A)) (c : Preserves M (extension W B))
    (h : R ∈ extension U A ∧ Relative.Infinite (extension U A) R ∨
      R ∈ extension W B ∧ Relative.Infinite (extension W B) R)
    (left : R ∈ extension U A → Relative.Infinite (extension U A) R →
      (¬ RangeAt D V R → GCHAt (extension U A) R) ∧
      (RangeAt D V R → ∃ s ∈ extension U A, ∃ t ∈ extension U A,
        Next (extension U A) R s ∧ Next (extension U A) s t ∧ PowerSize (extension U A) R t))
    (right : R ∈ extension W B → Relative.Infinite (extension W B) R →
      (¬ RangeAt D V R → GCHAt (extension W B) R) ∧
      (RangeAt D V R → ∃ s ∈ extension W B, ∃ t ∈ extension W B,
        Next (extension W B) R s ∧ Next (extension W B) s t ∧ PowerSize (extension W B) R t)) :
    R ∈ M ∧ Relative.Infinite M R ∧ ∃ t ∈ M, Initial M t ∧
      PowerSize (extension U A) R t ∧ PowerSize (extension W B) R t ∧
      (∀ x ∈ extension U A, Initial (extension U A) x → (PowerSize (extension U A) R x ↔ x = t)) ∧
      (∀ x ∈ extension W B, Initial (extension W B) x → (PowerSize (extension W B) R x ↔ x = t)) ∧
      (RangeAt D V R → ¬ GCHAt (extension U A) R ∧ ¬ GCHAt (extension W B) R) := by
  have ground : R ∈ M ∧ Relative.Infinite M R := by
    rcases h with ⟨u,i,n⟩|⟨u,i,n⟩
    · exact ⟨no_new_ordinals height u i.1,ground_initial_of_initial U b g₀ i,n⟩
    · exact ⟨no_new_ordinals height u i.1,ground_initial_of_initial W b g₁ i,n⟩
  obtain ⟨hr,i,n⟩ := ground
  have u := generic_space b g₀
  have w := generic_space b g₁
  have h₀ := left (ground_subset_extension U (b.basic.checkFragment U) g₀ hr)
    ⟨(a.1 _ hr).mp i,n⟩
  have h₁ := right (ground_subset_extension W (b.basic.checkFragment W) g₁ hr)
    ⟨(c.1 _ hr).mp i,n⟩
  have eq : ∃ t ∈ extension U A, t ∈ extension W B ∧ Initial (extension U A) t ∧
      Initial (extension W B) t ∧ PowerSize (extension U A) R t ∧ PowerSize (extension W B) R t ∧
      (RangeAt D V R → ¬ GCHAt (extension U A) R ∧ ¬ GCHAt (extension W B) R) := by
    by_cases s : RangeAt D V R
    · obtain ⟨x,hx,y,hy,k₀,j₀,p₀⟩ := h₀.2 s
      obtain ⟨z,hz,t,ht,k₁,j₁,p₁⟩ := h₁.2 s
      obtain rfl := compareNext height a c hx hz k₀ k₁
      obtain rfl := compareNext height a c hy ht j₀ j₁
      exact ⟨_,hy,ht,j₀.2.1,j₁.2.1,p₀,p₁,
        fun _ => ⟨failsAt u hx hy k₀ j₀ p₀,failsAt w hz ht k₁ j₁ p₁⟩⟩
    obtain ⟨x,hx,k₀,p₀⟩ := h₀.1 s
    obtain ⟨z,hz,k₁,p₁⟩ := h₁.1 s
    obtain rfl := compareNext height a c hx hz k₀ k₁
    exact ⟨_,hx,hz,k₀.2.1,k₁.2.1,p₀,p₁,fun f => (s f).elim⟩
  obtain ⟨t,ht,ht',j,k,p,q,f⟩ := eq
  exact ⟨hr,⟨i,n⟩,_,no_new_ordinals height ht j.1,ground_initial_of_initial U b g₀ j,p,q,
    fun x hx y => ⟨fun z => samePower u hx ht y j z p,fun e => e.symm ▸ p⟩,
    fun x hx y => ⟨fun z => samePower w hx ht' y k z q,fun e => e.symm ▸ q⟩,f⟩

end IU1712.Stock
end
