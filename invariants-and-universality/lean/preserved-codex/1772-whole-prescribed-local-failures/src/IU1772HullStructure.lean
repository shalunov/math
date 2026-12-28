import IU1772HullParameters
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Hulls
open IUActualGroundForcing ZFSet Thin Spines
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable {G : Set (Bank.site (Data.bank d₀) hi).Conditions} (gen : Generic (Bank.site (Data.bank d₀) hi) G)
local notation "N₁" => extension P₀ G
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀

include lbl gen B in
theorem bounded_structure (h : Hyp M D L)
    (k : K ∈ books M (raw M (A₀).carrier n t e) t)
    (rm : R ∈ N₁) (rd : TrimRead P₀ G n t e R) :
    ∃ U ∈ N₁, Transitive U ∧ L ⊆ U ∧ Indexed N₁ U ∧ (∃ k, Tower N₁ L k U) ∧
      Contains U (parameters (e := e) d₀ hi hn ht hy K R) ∧ Witnesses N₁ U := by
  have W := generic_space B gen
  have W₀ := d₀.space
  have sub := ground_subset_extension P₀ (B.basic.checkFragment P₀) gen
  obtain ⟨tr,up⟩ := preparation_index d₀ hi lbl gen B h
  have pc := reaches_site d₀ hi lbl gen B h
  have qc := reaches_first d₀ hi lbl gen B hn ht hy h
  have ac : Reaches M N₁ L (A₀).carrier := Reaches.product W up pc qc
  have po := reaches_order W up sub (P := P₀) pc
  have qo := reaches_order W up sub (P := Q₀) qc
  have ao := reaches_order W up sub (P := A₀) ac
  have nr : Reaches M N₁ L n := at_base lbl.1
  have ty : Reaches M N₁ L t := at_base lbl.2.1
  have ey : Reaches M N₁ L e := at_base lbl.2.2.1
  have et := Reaches.product W up ey ty
  have tt := Reaches.product W up ty ty
  have row := Reaches.subset W up et rm rd.1
  have tm := trimTable_mem W₀ (P₀).carrier_mem hn ht (W₀.down d₀.bound lbl.2.2.1)
  have table := Reaches.subset W up (Reaches.product W up et pc) (sub tm) rel_sub
  have book := reaches_book W up sub W₀ d₀.ordinal d₀.bound lbl.2.1 lbl.2.2.1 hn
    (A₀).carrier_mem ac k
  have gc : request M t (A₀).carrier K ∈ M := guest_mem W₀ ht (A₀).carrier_mem
    (zero_mem W₀ ht (A₀).carrier_mem (books_iff.mp k).2.1)
  have guest := Reaches.subset W up (Reaches.product W up tt ac) (sub gc) rel_sub
  have host' := Reaches.subset W up (Reaches.product W up tt ac)
    (sub (host_mem W₀ ht (A₀).carrier_mem)) rel_sub
  have all (x) (m : x ∈ parameters (e := e) d₀ hi hn ht hy K R) : Reaches M N₁ L x := by
    simp only [parameters,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact nr
    · exact ty
    · exact ey
    · exact pc
    · exact po
    · exact qc
    · exact qo
    · exact ac
    · exact ao
    · exact book
    · exact guest
    · exact host'
    · exact table
    exact row
  obtain ⟨U,l,_,all'⟩ := gather all (base_level W sub (base_index W₀ h) d₀.ordinal)
  have idx := in_extension W tr l.2.2.1
  exact ⟨U,idx.1,l.2.1,l.1,idx,l.2.2.2,all',witnesses W idx⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Hulls
end
