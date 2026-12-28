import IU1772CeilingCollection
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Q Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}

theorem exceeds_towers (W : Space N) (o : OrdinalSet L) (lm : L ∈ N)
    (p : PairClosed H) (u : U ∈ H) {m : Nat} (b : Tower N L m Z) :
    ¬H ⊆ Z := by
  intro sub
  induction m generalizing Z with
  | zero =>
    have e : Z = L := b
    exact pair_not_ordinal o (e ▸ sub (p _ u _ u))
  | succ m ih =>
    obtain ⟨V,t,v⟩ := b
    have tr := (tower_transitive W o lm t).2
    refine ih t ?_
    intro x l
    have k := ((v.2 _).mp (sub (p _ l _ l))).2
    have s : ({x} : ZFSet.{u}) ∈ V := k (mem_pair.mpr (.inl rfl))
    exact tr _ s (mem_singleton.mpr rfl)

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable {G : Set (Bank.site (Data.bank d₀) hi).Conditions} (gen : Generic (Bank.site (Data.bank d₀) hi) G)
local notation "N₁" => extension P₀ G
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀


include B in
theorem preparation_height (h : Hyp M D L) :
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
            (∃ m, Tower Np L m U) ∧ (∀ F, ¬History t U F) ∧
            ∃ χ ∈ M, L ∈ χ ∧ Regular M χ ∧ SmallIn M χ (P₀).carrier ∧
              Stable Np χ ∧ SmallIn Np χ U ∧ U ∈ sectionH Np χ ∧
              Hulls.Contains (sectionH Np χ) (parameters (e := e) d₀ hi hn ht hy K R) ∧
              (∀ Z m, Tower Np L m Z → ¬sectionH Np χ ⊆ Z) ∧ Criterion P₀ G χ := by
  obtain ⟨Y,read,b⟩ := preparation_tables d₀ hi lbl B hn ht hy h
  refine ⟨Y,read,?_⟩
  intro K k G g Nu Np R
  obtain ⟨rt,c,rd,locks,tr,hits,all,U,m,trans,sub,idx,params,tab,⟨j,tw⟩,lim⟩ := b _ k _ g
  have W := d₀.space
  have V₀ := generic_space B g
  have u := ground_subset_extension P₀ (B.basic.checkFragment P₀) g
  obtain ⟨un,up⟩ := preparation_index d₀ hi lbl g B h
  obtain ⟨dn,rn,nt,_⟩ := d₀.true_labels hi lbl
  have high : High n n := fun _ l => larger W d₀.dom dn hi hn rn l
  obtain ⟨O,om,o,on'⟩ := digits W hn rn.1.1 high dn
  have size := tower_size V₀ u up (base_index W h) tw
  obtain ⟨χ,cm,lc,r,p,a,s,f,d⟩ :=
    above_parameters W h B g un up (site_index d₀ hi h) om o
      (fun _ l => d₀.ordinal.1 _ lbl.1 _ (on' l)) lbl.2.1 nt.1 trans size
  refine ⟨rt,c,rd,locks,tr,hits,all,U,m,trans,sub,idx,params,tab,⟨j,tw⟩,lim,χ,cm,lc,r,p,a,s,f,
    fun _ l => a.2.1 _ f (params _ l),?_,d⟩
  intro Z j' tw'
  exact exceeds_towers V₀ d₀.ordinal (u d₀.bound) a.2.2.2.2.1 f tw'

end MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
end
