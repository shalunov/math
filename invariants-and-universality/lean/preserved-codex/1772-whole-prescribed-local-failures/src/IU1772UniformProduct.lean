import IU1772UniformTables
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
open IUActualGroundForcing ZFSet Thin Spines Hulls
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Q Γ Ξ Ω Δ : ZFSet.{u}}


variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable {G : Set (Bank.site (Data.bank d₀) hi).Conditions} (gen : Generic (Bank.site (Data.bank d₀) hi) G)
local notation "N₁" => extension P₀ G
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀


include B in
theorem preparation_tables (h : Hyp M D L) :
    ∃ Y : Code P₀, ReadsTable P₀ (trimTable M (P₀).carrier n t e) Y ∧
      ∀ K ∈ books M (raw M (A₀).carrier n t e) t,
        ∀ G : Set (P₀).Conditions, Generic P₀ G →
          let Nu := extension (upper d₀ lbl) (upperFilter P₀ (upper d₀ lbl) G)
          let Np := extension P₀ G
          let R := Y.get G
          Regular Np t ∧ OldClub Nu Np t ∧ TrimRead P₀ G n t e R ∧
          LockedIntersections M n t e R ∧ TrueTrims Np n t e R ∧ HitsClubs M Np n t e R ∧
          (∀ U, Indexed Np U → Tables Np U) ∧
          ∃ U ∈ Np, Transitive U ∧ L ⊆ U ∧ Indexed Np U ∧
            Hulls.Contains U (parameters (e := e) d₀ hi hn ht hy K R) ∧ Tables Np U ∧
            (∃ m, Tower Np L m U) ∧ ∀ F, ¬History t U F := by
  obtain ⟨Y,read,b⟩ := station_prerequisites d₀ hi lbl B hn ht hy h
  refine ⟨Y,read,?_⟩
  intro K k G g Nu Np R
  obtain ⟨rt,c,rd,locks,tr,hits,U,m,trans,sub,idx,params,_,tw,lim⟩ := b _ k _ g
  have W := generic_space B g
  have z := ground_subset_extension P₀ (B.basic.checkFragment P₀) g
  obtain ⟨dn,_,nt,_⟩ := d₀.true_labels hi lbl
  have high : High t t := fun _ a => larger W (z hn) nt.1 dn (z ht) rt a
  have all (U) := fun (hx : Indexed Np U) => tables_above W (z ht) rt.1.1 high nt.1 hx
  exact ⟨rt,c,rd,locks,tr,hits,all,U,m,trans,sub,idx,params,all _ idx,tw,lim⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
end
