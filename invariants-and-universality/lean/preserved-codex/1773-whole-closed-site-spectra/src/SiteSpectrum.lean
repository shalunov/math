import SitePoints
import SiteWitnesses

/-! Corollary 17.7.3, uni:val:spectrum. The same scale and actual product
are retained in the public calculation and in the model interface. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace ClosedSites
open Set Cardinal Ordinal Order Filter
open scoped Classical
open EastonGround SparseSpectrum MixedBV MixedSupport MixedSupport.Gate
open MixedBV.Ground MixedBV.Ground.Relative IUActualGroundForcing
variable {κ : Cardinal.{u}} {α : Ordinal.{u}} {A : GroundScale κ 0}
    {gch : ∀ t : Cardinal.{u}, ℵ₀ ≤ t → (2 : Cardinal) ^ t = succ t}
    {S : Set (Index κ)}


namespace Model
variable {M L V a : ZFSet.{u}}
local notation "D" => MixedBV.Ground.ord κ.ord.cof.ord

/-- Ground tables can be supplied before a filter is chosen. Match is
only an equivalence between interpretations of the display. -/
def Available (E : Products A gch) : Prop :=
  ∀ (M L V : ZFSet.{u}) (B : GroundZF M)
    (hyp : Hyp M D L) (hv : V ∈ M) (_v : Scale M D L V)
    (C : ∀ S : allowed M κ.ord.cof.ord, Contains (ProductOrder (E S.val).d) M)
    (S : allowed M κ.ord.cof.ord),
    ∃ T E' J, ∃ t : Table M D L V (siteSet S.val) T E' J,
      ∀ {G : Set (stage (C S)).forcing.Conditions} (h : Generic (stage (C S)).forcing G),
        Match h B hyp.index hv t.selected.1

theorem prepare (E : Products A gch) : Available E := by
  intro M L V B hyp hv v C S
  obtain ⟨R,P,r,f⟩ := ((E S.val).interpret M (C S) B).1 _ _ hyp
  obtain ⟨τ,η,J,t,_,_,h⟩ := f V ((r.rows.2 _).mpr ⟨hv,v⟩) (siteSet S.val)
    ((r.choices.2 _).mpr ⟨S.property,sites_inside S.val⟩)
  exact ⟨τ,η,J,t,h⟩

/-- Either the local typed choice, or a single ground relation of
countable cofinal ranges independent of X, suffices. -/
def Choices (M : ZFSet.{u}) (δ : Ordinal.{u}) : Prop :=
  LadderChoice M δ ∨ ∃ R ∈ M, Lists δ R

theorem Choices.obtain_ladders {δ : Ordinal.{u}} (h : Choices M δ) (U : Space M)
    (hd : MixedBV.Ground.ord δ ∈ M) : LadderChoice M δ := by
  rcases h with h|⟨R,hr,r⟩
  · exact h
  · exact from_ranges U hd hr r

/-- At the Boolean and named-filter layers the precise ground range
does not require the forcing statement for internal minima. -/
def GroundConclusion (E : Products A gch) : Prop :=
  ∀ M : ZFSet.{u}, Space M → D ∈ M → Choices M κ.ord.cof.ord →
    (∀ X : Set (Iic κ.ord.cof.ord),
      (∃ S : allowed M κ.ord.cof.ord, names E S.val = X) ↔
        closedSet X ∈ M ∧ Admissible X) ∧
    ∀ C : ∀ S : allowed M κ.ord.cof.ord, Contains (ProductOrder (E S.val).d) M,
      GroundZF M →
    ∀ G : ∀ S, Set (stage (C S)).forcing.Conditions,
    ∀ g : ∀ S, Generic (stage (C S)).forcing (G S),
    ∀ X : Set (Iic κ.ord.cof.ord),
      (∃ S, pointSpectrum A ((stage (C S)).generic (g S)).point = X) ↔
        closedSet X ∈ M ∧ Admissible X

theorem ground_conclusion (E : Products A gch) (named : BooleanConclusion E) :
    GroundConclusion E := by
  intro M U hd choices
  have eq := ground_range U hd (choices.obtain_ladders U hd)
  constructor
  · intro X
    have h (s) := (named.1 s).2.2
    simp only [h]
    exact eq X
  · intro C B G g X
    have h (s) := (at_points E named s.val M (C s) B (G s) (g s)).2.1
    simp only [h]
    exact eq X

/-- Internal assertion for a common ground and one fixed row. For each
ground S the inputs below use the very same standard coding of the
very same product that supplied PrintedDisplays at S. -/
def InternalConclusion (E : Products A gch) : Prop :=
  ∀ (M L V a : ZFSet.{u}) (B : GroundZF M)
    (hyp : Hyp M D L) (hv : V ∈ M), Scale M D L V → AlephBound M L V a →
    Choices M κ.ord.cof.ord →
  ∀ C : ∀ S : allowed M κ.ord.cof.ord, Contains (ProductOrder (E S.val).d) M,
  ∀ G : ∀ S, Set (stage (C S)).forcing.Conditions,
  ∀ g : ∀ S, Generic (stage (C S)).forcing (G S),
  ∀ T U J : allowed M κ.ord.cof.ord → ZFSet.{u},
  ∀ t : ∀ S, Table M D L V (siteSet S.val) (T S) (U S) (J S),
    (∀ S, Required (stage (C S)) B (G S) hyp.index hv (t S).selected.1) →
    let N := fun S => extension (stage (C S)).forcing (G S)
    (∀ S, Preserves M (N S) ∧ Scale (N S) D L V ∧
      Table (N S) D L V (siteSet S.val) (T S) (U S) (J S) ∧ Display (N S) D V (J S) ∧
      ReadMinima (stage (C S)) B (g S) ∧ Values (N S) L V (J S) S.val ∧
      spectrum (N S) L V κ.ord.cof.ord = accumulation S.val ∧
      spectrum (N S) L V κ.ord.cof.ord = names E S.val ∧
      spectrum (N S) L V κ.ord.cof.ord =
        pointSpectrum A ((stage (C S)).generic (g S)).point ∧
      (CodesRow A V → L = MixedBV.Ground.ord κ.ord ∧
        ∀ i : Iic κ.ord.cof.ord, initialUnion L V i.val =
          MixedBV.Ground.ord (cutSize A.ν i.val).ord)) ∧
    (∀ X : Set (Iic κ.ord.cof.ord), closedSet X ∈ M → Admissible X →
      ∃ F : System X, ∃ h : siteSet (unionSites F) ∈ M,
        spectrum (N ⟨unionSites F,h⟩) L V κ.ord.cof.ord = X) ∧
    ∀ X : Set (Iic κ.ord.cof.ord),
      (∃ S, spectrum (N S) L V κ.ord.cof.ord = X) ↔
        closedSet X ∈ M ∧ IsClosed X ∧
          ∀ i ∈ X, ¬ AccPt i (Filter.principal X) → i.val.cof = ℵ₀

theorem interpret (E : Products A gch) (named : BooleanConclusion E) :
    InternalConclusion E := by
  intro M L V a B hyp hv scale bound choices C G g T U J t req
  have sem (s : allowed M κ.ord.cof.ord) :=
    ((E s.val).interpret M (C s) B).2 (G s) (g s)
  have each (s : allowed M κ.ord.cof.ord) :=
    at_filter (sem s).1 (sem s).2.2.1 hyp hv scale bound (t s) (req s)
  have hit (s : allowed M κ.ord.cof.ord) :
      spectrum (extension (stage (C s)).forcing (G s)) L V κ.ord.cof.ord =
        accumulation s.val := (each s).2.2.2.2.2.2
  have U₀ : Space M := by
    have sub : D ⊆ D := fun _ h => h
    let s : allowed M κ.ord.cof.ord :=
      ⟨{j : Index κ | MixedBV.Ground.ord (position j) ∈ D},by
        rw [every_subset sub]
        exact hyp.index⟩
    exact (sem s).2.2.1.ground
  have choice := choices.obtain_ladders U₀ hyp.index
  refine ⟨?_,?_,?_⟩
  · intro s
    obtain ⟨p,row,tab,shown,read,vals,e⟩ := each s
    have H : Row (extension (stage (C s)).forcing (G s)) κ.ord.cof.ord L V :=
      ⟨(sem s).2.2.1.generic,(sem s).1.ground hyp.index,(sem s).1.ground hyp.bound,
        hyp.singular.1.1.1,(sem s).1.ground hv,row⟩
    have f := at_points E named s.val M (C s) B (G s) (g s)
    exact ⟨p,row,tab,shown,read,vals,e,e.trans (named.1 s.val).2.2.symm,
      e.trans f.2.1.symm,aligned H⟩
  · intro X hx h
    obtain ⟨F,hF⟩ := choice X hx h
    have hs := inverse_mem U₀ hyp.index hF
    exact ⟨F,hs,(hit ⟨_,hs⟩).trans (reconstruct h F)⟩
  · intro X
    simp only [hit]
    exact ground_range U₀ hyp.index choice X

end Model

/-- Public source consumer. The last implication keeps the generic
construction and the forced display explicit. -/
theorem uni_val_spectrum
    (gch : ∀ t : Cardinal.{u}, ℵ₀ ≤ t → (2 : Cardinal) ^ t = succ t)
    (hκ : κ.IsSingular) (hα : κ = ℵ_ α) (hn : ℵ_ κ.ord ≠ κ) :
    Nonempty (GroundScale κ α.card) ∧
    ∀ ν : Index κ → Cardinal.{u}, (∀ i, (ν i).IsRegular) → (∀ i, ν i < κ) →
      (∀ b < κ, ∃ i, b < ν i) → (∀ i, (∀ j, i ≤ j) → κ.ord.cof < ν i) →
      Spacing ν → (∀ i, (∀ j, i ≤ j) → α.card < ν i) →
      ∃ A : GroundScale κ 0, A.ν = ν ∧ cutSize ν κ.ord.cof.ord = κ ∧
        IsSuccLimit κ.ord.cof.ord ∧
        (∀ i : Iic κ.ord.cof.ord, IsSuccLimit i.val →
          (cutSize ν i.val).ord.cof ≤ κ.ord.cof ∧ (cutSize ν i.val).IsSingular ∧
          (∃ β, cutSize ν i.val = ℵ_ β ∧ β ≤ α ∧ β.card ≤ α.card ∧ α.card < cutSize ν i.val) ∧
          ℵ_ (cutSize ν i.val).ord ≠ cutSize ν i.val) ∧
        Nonempty (Products A gch) ∧ ∀ E : Products A gch,
          BooleanConclusion E ∧ FilterConclusion E ∧ Model.GroundConclusion E ∧
            Model.Available E ∧ Model.InternalConclusion E := by
  refine ⟨scale_choice hκ hα hn,?_⟩
  intro ν regular below cof first spacing large
  obtain ⟨B,e,_,_⟩ := uni_val_mixed_interpretation gch hκ ν regular below cof first spacing ∅
  subst ν
  refine ⟨B,rfl,terminal B,end_limit hκ,?_,public_products B gch hκ,?_⟩
  · exact fun i h => ⟨cofinality_bound B i.property h,threshold hα large i.property h⟩
  · intro E
    have namesOk := boolean_conclusion hα large E
    exact ⟨namesOk,at_points E namesOk,Model.ground_conclusion E namesOk,
      Model.prepare E,Model.interpret E namesOk⟩

end ClosedSites
end
