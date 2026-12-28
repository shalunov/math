import IU1772ElementarySeeds
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Elementary
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀

include B lbl in
theorem preparation_basis (h : Hyp M D L) (z : CollectionZF M) :
    ∃ Y : Code P₀, ReadsTable P₀ (trimTable M (P₀).carrier n t e) Y ∧
      ∀ K ∈ books M (raw M (A₀).carrier n t e) t,
        ∀ G : Set (P₀).Conditions, Generic P₀ G →
          let Np := extension P₀ G
          let R := Y.get G
          Arithmetic Np n t ∧ TrimRead P₀ G n t e R ∧
          LockedIntersections M n t e R ∧ TrueTrims Np n t e R ∧ HitsClubs M Np n t e R ∧
          ∃ χ ∈ M, L ∈ χ ∧ Regular M χ ∧
            Stable Np χ ∧ Indexed Np (sectionH Np χ) ∧
            (∃ a : Code P₀, ∀ F : Set (P₀).Conditions, Generic P₀ F →
                a.get F = sectionH (extension P₀ F) χ) ∧
            ∃ F A, Adequate Np n (sectionH Np χ) F A ∧
              Hulls.Contains A (parameters (e := e) d₀ hi hn ht hy K R) ∧
              ∀ j ∈ e, ∃ y ∈ t, pair j y ∈ R ∧ Cof M y n ∧ Cof Np y n ∧
                ∃ Z ∈ sectionH Np χ, ElementaryIn Z (sectionH Np χ) ∧ Below Np Z n ∧
                  Model (sectionH Np χ) F A Z ∧ (∀ x ∈ t, x ∈ y ↔ x ∈ Z) := by
  obtain ⟨Y,read,b⟩ := preparation_model d₀ hi lbl B hn ht hy h z
  refine ⟨Y,read,?_⟩
  intro K k G g Np R
  obtain ⟨_,rt,_,rd,l,tr,hit,χ,cm,lc,r,_,st,um,idx,params,tables,_,_,_,_,_,_,a,ae⟩ :=
    b K k G g
  have ar := arithmetic d₀ hi lbl g B h rt
  have tc := r.1.1.1 _ lc _ lbl.2.1
  obtain ⟨F,A,d,q⟩ := prepare (generic_space B g) ar st tc um tables params
  refine ⟨ar,rd,l,tr,hit,χ,cm,lc,r,st,idx,⟨a,fun _ v => (ae _ v).1⟩,F,A,d,q,?_⟩
  intro j je
  obtain ⟨fm,o,u,m,s,c,_,elem⟩ := d
  obtain ⟨y,yt,p,m',n',Z,b',l',k',s',eq⟩ :=
    station_hit d₀ hi lbl g B h rt hit tr st tc um fm o u m s c je
  exact ⟨y,yt,p,m',n',Z,b',elem _ l' k',s',k',eq⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Elementary
end
