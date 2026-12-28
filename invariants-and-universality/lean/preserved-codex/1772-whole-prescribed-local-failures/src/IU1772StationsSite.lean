import IU1772StationsChain
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Stations
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary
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
theorem preparation_chains (h : Hyp M D L) (z : CollectionZF M) :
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
            ∀ j ∈ e, ∃ F ∈ Np, F ∈ sectionH Np χ ∧
              Chain M Np n t (sectionH Np χ) R j F (parameters (e := e) d₀ hi hn ht hy K R) ∧
              ∃ Z : Code P₀, Z.get G = F := by
  obtain ⟨Y,read,b⟩ := preparation_basis d₀ hi lbl B hn ht hy h z
  refine ⟨Y,read,?_⟩
  intro K k G g Np R
  obtain ⟨ar,rd,l,tr,hit,χ,cm,lc,r,st,idx,name,F,A,d,q,_⟩ := b K k G g
  refine ⟨ar,rd,l,tr,hit,χ,cm,lc,r,st,idx,name,?_⟩
  intro j je
  have tc := r.1.1.1 _ lc _ lbl.2.1
  have W := generic_space B g
  have sub := ground_subset_extension P₀ (B.basic.checkFragment P₀) g
  have jm := sub (d₀.space.down (d₀.space.down d₀.bound lbl.2.2.1) je)
  obtain ⟨f,fm,fu,u⟩ := build W ar st tc idx d hit tr je (Y.mem G) jm
  have row : ∀ y ∈ t, pair j y ∈ R → Cof M y n ∧ Cof Np y n :=
    fun _ yt p => ⟨((rd.2 j je _ yt).mp p).1,tr j je _ yt p⟩
  obtain ⟨v,m,c,e⟩ := (mem_extension P₀ G f).mp fm
  exact ⟨f,fm,fu,read_chain W idx.1 ar.rt.1.1 d q row u,⟨v,m,c⟩,e.symm⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Stations
end
