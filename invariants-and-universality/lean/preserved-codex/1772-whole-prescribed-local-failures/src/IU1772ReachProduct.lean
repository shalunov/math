import IU1772ReachGeneration
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Reach
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}

variable {Q : InternalForcing M} {G : Set P.Conditions} {m k' : Nat}


variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable {G : Set (Bank.site (Data.bank d₀) hi).Conditions} (gen : Generic (Bank.site (Data.bank d₀) hi) G)
local notation "N₁" => extension P₀ G
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀


include B in
theorem preparation_collection (h : Hyp M D L) :
    ∃ Y : Code P₀, ReadsTable P₀ (trimTable M (P₀).carrier n t e) Y ∧
      ∀ K ∈ books M (raw M (A₀).carrier n t e) t,
        ∀ G : Set (P₀).Conditions, Generic P₀ G →
          let Nu := extension (upper d₀ lbl) (upperFilter P₀ (upper d₀ lbl) G)
          let Np := extension P₀ G
          let R := Y.get G
          Regular Np t ∧ OldClub Nu Np t ∧ TrimRead P₀ G n t e R ∧
          LockedIntersections M n t e R ∧ TrueTrims Np n t e R ∧ HitsClubs M Np n t e R ∧
          (∀ U, Indexed Np U → Tables Np U) ∧
          (∀ x ∈ parameters (e := e) d₀ hi hn ht hy K R, Built M x) ∧
          Required P₀ G t ∧
          (∀ ρ, Built M ρ → ¬Closed Np t (val P₀ G ρ)) ∧
          ∃ U ∈ Np, Transitive U ∧ L ⊆ U ∧ Indexed Np U ∧
            Hulls.Contains U (parameters (e := e) d₀ hi hn ht hy K R) ∧ Tables Np U ∧
            (∃ m, Tower Np L m U) ∧ (∀ F, ¬History t U F) ∧
            ∃ χ ∈ M, L ∈ χ ∧ Regular M χ ∧ SmallIn M χ (P₀).carrier ∧
              Stable Np χ ∧ SmallIn Np χ U ∧ U ∈ sectionH Np χ ∧
              Hulls.Contains (sectionH Np χ) (parameters (e := e) d₀ hi hn ht hy K R) ∧
              (∀ Z m, Tower Np L m Z → ¬sectionH Np χ ⊆ Z) ∧ Criterion P₀ G χ ∧
              (∀ Y, Pow Np (prod χ χ) Y → ∀ A, Built M A →
                ∃ z ∈ valid Np χ Y, ∀ σ ∈ A, ¬Ceiling.Point Np χ z (val P₀ G σ)) := by
  obtain ⟨Y,read,b⟩ := preparation_height d₀ hi lbl B hn ht hy h
  refine ⟨Y,read,?_⟩
  intro K k G g Nu Np R
  obtain ⟨rt,c,rd,locks,tr,hits,all,U,m,trans,sub,idx,params,tab,⟨j,tw⟩,lim,
    χ,cm,lc,r,p,a,s,f,params',high,crit⟩ := b _ k _ g
  obtain ⟨dn,rn,nt,_⟩ := d₀.true_labels hi lbl
  have u := required_filter B g (preparation_index d₀ hi lbl g B h).1 hn dn hi rn ht nt.1 rt.1.1
  have tu : Built M U := finite_tower d₀.ordinal tw
  exact ⟨rt,c,rd,locks,tr,hits,all,fun x l => tu.down (params _ l),u,fun _ l => no_generation B u l,
    U,m,trans,sub,idx,params,tab,⟨j,tw⟩,lim,χ,cm,lc,r,p,a,s,f,params',high,crit,
    fun _ q _ l => no_reservoir B u cm (r.1.1.1 _ lc _ lbl.2.1) a q l⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Reach
end
