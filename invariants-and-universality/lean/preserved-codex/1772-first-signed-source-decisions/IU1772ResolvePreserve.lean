import IU1772ResolveValues
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}


namespace Fusion
variable {d h l s Z I B₀ : ZFSet.{u}}

variable {N : ZFSet.{u}}

theorem inverse_cofinal (W : Space N) (ht : t ∈ N) (hi : I ∈ t)
    (fm : f ∈ N) (inj : Injects t I f) : ∃ g ∈ N, Cofinal I t g := by
  have im := W.down ht hi
  let R := pairSep (fun i y => pair y i ∈ f ∨ y = I ∧ ∀ x ∈ t, pair x i ∉ f) I t
  have v := (two fm im).cons ht
  have rm : R ∈ N := relation W im ht v _
    ((Test.edge W Slot.new Slot.new.up (parameter v 1).up.up).or
      ((Test.eq Slot.new (parameter v 2).up.up).and
        (Test.every W (parameter v 0).up.up (Test.edge W Slot.new Slot.new.up.up
          (parameter v 1).up.up.up).not)))
  refine ⟨_,rm,⟨rel_sub,?_⟩,?_⟩
  · intro i k
    by_cases ex : ∃ y ∈ t, pair y i ∈ f
    · obtain ⟨y,m,e⟩ := ex
      refine ⟨_,rel_pair.mpr ⟨k,m,.inl e⟩,?_⟩
      intro z l
      exact inj.2 _ _ _ ((rel_pair.mp l).2.2.resolve_right (fun r => r.2 _ m e)) e
    refine ⟨I,rel_pair.mpr ⟨k,hi,.inr ⟨rfl,fun x m b => ex ⟨x,m,b⟩⟩⟩,?_⟩
    intro z l
    obtain ⟨_,m,r⟩ := rel_pair.mp l
    exact (r.resolve_left (fun e => ex ⟨z,m,e⟩)).1
  intro y m
  obtain ⟨i,e,_⟩ := inj.1.2 _ m
  have k := (pair_mem_prod.mp (inj.1.1 e)).2
  exact ⟨i,k,y,m,rel_pair.mpr ⟨k,m,.inl e⟩,.inl rfl⟩

theorem same_cof (sub : M ⊆ N) (short : NoShort M N n) (hz : z ∈ M)
    (co : Cof M z n) : Cof N z n := by
  obtain ⟨o,⟨f,fm,u⟩,r⟩ := co
  refine ⟨o,⟨f,sub fm,u⟩,?_⟩
  rintro I hi ⟨g,k,l⟩
  exact r _ hi ⟨_,short I hi z hz g k l.1,l⟩

theorem same_regular (W : Space N) (sub : M ⊆ N) (short : NoShort M N n)
    (hn : n ∈ M) (rt : Regular M n) : Regular N n := by
  have c := same_cof sub short hn rt.2
  refine ⟨⟨rt.1.1,?_⟩,c⟩
  rintro I hi ⟨f,k,l⟩
  exact c.2.2 _ hi (inverse_cofinal W (sub hn) hi k l)

def TrueTrims (N n t e R : ZFSet.{u}) :=
  ∀ j ∈ e, ∀ z ∈ t, pair j z ∈ R → Cof N z n

theorem trim_cof {G : Set P.Conditions} (sub : M ⊆ N) (short : NoShort M N n)
    (ht : t ∈ M) (read : TrimRead P G n t e R) : TrueTrims N n t e R :=
  fun _ hj _ hz m => same_cof sub short (P.down ht hz) ((read.2 _ hj _ hz).mp m).1


variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi

local notation "Top₀" => upper d₀ lbl
include lbl

theorem above (B : GroundZF M) (h : Hyp M D L)
    {G : Set (P₀).Conditions} (gen : Generic P₀ G) (read : TrimRead P₀ G n t e R) :
    let Gt := upperFilter P₀ Top₀ G
    let Nt := extension Top₀ Gt
    let Np := extension P₀ G
    Generic Top₀ Gt ∧ NoShort M Nt t ∧ Regular Nt t ∧ Regular Nt n ∧ TrueTrims Nt n t e R ∧
    HitsClubs M Nt n t e R ∧ NoShort M Np n ∧ Regular Np n ∧ TrueTrims Np n t e R := by
  intro Gt Nt Np
  have W := d₀.space
  have hn := indexed_part W (base_index W h) d₀.ordinal lbl.1
  have ht := indexed_part W (base_index W h) d₀.ordinal lbl.2.1
  obtain ⟨dn,reg,nt,_⟩ := d₀.true_labels hi lbl
  have rt := successor_regular W h hn reg dn hi ht nt
  have gt := upper_generic d₀ hi lbl gen
  have st := no_short B ht.1 rt.1.1 (top_index d₀ lbl h) (top_closed d₀ lbl h hi) gt
  have sn : NoShort M Nt n := fun i k => st i (rt.1.1.1 _ nt.1 _ k)
  have sp := no_short B hn.1 reg.1.1 (site_index d₀ hi h) (site_closed d₀ hi lbl h) gen
  have at' := ground_subset_extension Top₀ (B.basic.checkFragment Top₀) gt
  have ap := ground_subset_extension P₀ (B.basic.checkFragment P₀) gen
  exact ⟨gt,st,same_regular (generic_space B gt) at' st ht.1 rt,
    same_regular (generic_space B gt) at' sn hn.1 reg,trim_cof at' sn ht.1 read,
    old_clubs d₀ hi lbl B h gen read,sp,same_regular (generic_space B gen) ap sp hn.1 reg,
    trim_cof ap sp ht.1 read⟩

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
