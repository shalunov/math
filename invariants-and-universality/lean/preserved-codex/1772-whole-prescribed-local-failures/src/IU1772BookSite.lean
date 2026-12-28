import IU1772BookRepeat
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Book
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations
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

include lbl in
theorem bank_size (h : Hyp M D L) :
    let C := (A₀).carrier
    let U := raw M C n t e
    let Z := books M U t
    Capacity M n t e ∧ Fits M e (P₀).carrier ∧ Fits M e (Q₀).carrier ∧
      Fits M e C ∧ Fits M e U ∧ Fits M e Z ∧
      (∀ K ∈ Z, Below M K t) ∧ ∃ F ∈ M, Scheduled e Z F := by
  intro C U Z
  have W := d₀.space
  have idx := fun {x} (k : x ∈ L) => indexed_part W (base_index W h) d₀.ordinal k
  obtain ⟨dn,rn,nt,te⟩ := d₀.true_labels hi lbl
  have c := capacity W h hi dn rn nt te (idx lbl.1) (idx lbl.2.1) (idx lbl.2.2.1)
  have a := fits_preparation d₀ hi lbl h c
  have b : Fits M e (Q₀).carrier := fits_first W h dn hi c hy
  have z : Fits M e C := c.join W a b
  have u := fits_raw W h dn hi c z
  have l := fits_books W h dn hi c u
  exact ⟨c,a,b,z,u,l,fun _ k => matrix_small W h c u k,schedule W c l (empty_book W ht)⟩

include B lbl in
theorem scheduled_names (h : Hyp M D L) (col : CollectionZF M) :
    let C := (A₀).carrier
    let U := raw M C n t e
    let Z := books M U t
    Fits M e U ∧ Fits M e Z ∧ ∃ F ∈ M, Scheduled e Z F ∧
    ∃ W : Code P₀, ReadsTable P₀ (trimTable M (P₀).carrier n t e) W ∧
      ∀ K ∈ Z, ∃ χ ∈ M, L ∈ χ ∧ Regular M χ ∧ Indexed M χ ∧ ∃ H : Code P₀,
        ∀ j ∈ e, pair j K ∈ F → ∃ N : Code P₀,
          ∀ G : Set (P₀).Conditions, Generic P₀ G →
            let Np := extension P₀ G
            let R := W.get G
            H.get G = sectionH Np χ ∧ Stable Np χ ∧ Indexed Np (sectionH Np χ) ∧
            TrimRead P₀ G n t e R ∧ N.get G ∈ sectionH Np χ ∧
            Chain M Np n t (sectionH Np χ) R j (N.get G)
              (parameters (e := e) d₀ hi hn ht hy K R) := by
  intro C U Z
  obtain ⟨_,_,_,_,u,b,_,F,m,s⟩ := bank_size d₀ hi lbl hn ht hy h
  obtain ⟨W,r,l⟩ := Uniformity.preparation_names d₀ hi lbl B hn ht hy h col
  refine ⟨u,b,F,m,s,W,r,?_⟩
  intro K k
  obtain ⟨χ,cm,lc,r,ic,H,q⟩ := l K k
  refine ⟨χ,cm,lc,r,ic,H,?_⟩
  intro j je _
  obtain ⟨N,p⟩ := q _ je
  refine ⟨N,?_⟩
  intro G g Np R
  obtain ⟨eq,st,i,rd,_,_,l,u⟩ := p _ g
  exact ⟨eq,st,i,rd,l,u⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Book
end
