import IU1772CollectSection
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Collect
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}


variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀

include B in
theorem preparation_model (h : Hyp M D L) (z : CollectionZF M) :
    ∃ Y : Code P₀, ReadsTable P₀ (trimTable M (P₀).carrier n t e) Y ∧
      ∀ K ∈ books M (raw M (A₀).carrier n t e) t,
        ∀ G : Set (P₀).Conditions, Generic P₀ G →
          let Nu := extension (upper d₀ lbl) (upperFilter P₀ (upper d₀ lbl) G)
          let Np := extension P₀ G
          let R := Y.get G
          CollectionZF Np ∧ Regular Np t ∧ OldClub Nu Np t ∧ TrimRead P₀ G n t e R ∧
          LockedIntersections M n t e R ∧ TrueTrims Np n t e R ∧ HitsClubs M Np n t e R ∧
          ∃ χ ∈ M, L ∈ χ ∧ Regular M χ ∧ SmallIn M χ (P₀).carrier ∧
            Stable Np χ ∧ sectionH Np χ ∈ Np ∧ Indexed Np (sectionH Np χ) ∧
            Hulls.Contains (sectionH Np χ) (parameters (e := e) d₀ hi hn ht hy K R) ∧
            Tables Np (sectionH Np χ) ∧
            (∃ Y, Pow Np (prod χ χ) Y ∧ decoding Np χ Y ∈ Np ∧ NameBound P₀ G χ Y) ∧
            ∃ A ∈ M, ClosedNames (P₀).carrier A ∧ UniformBound P₀ χ A ∧ ¬Reach.Built M A ∧
              ∃ a : Code P₀, ∀ F : Set (P₀).Conditions, Generic P₀ F →
                a.get F = sectionH (extension P₀ F) χ ∧
                CheckFormula.Replace (extension P₀ F) (Ceiling.Point (extension P₀ F) χ) := by
  obtain ⟨Y,read,b⟩ := Reach.preparation_collection d₀ hi lbl B hn ht hy h
  refine ⟨Y,read,?_⟩
  intro K k G g Nu Np R
  obtain ⟨rt,old,rd,locks,tr,hits,_,_,_,_,_,_,_,_,_,_,_,_,_,χ,cm,lc,r,p,a,_,_,params,_,
    crit,obs⟩ := b _ k _ g
  obtain ⟨V,q,_,_,_,_,_,_,_,_,_,u⟩ := crit
  obtain ⟨A,am,c,l,f,eq⟩ := uniform_section B z P₀ cm r.1.1
  have m : sectionH Np χ ∈ Np := (eq G g).1 ▸ f.mem G
  obtain ⟨d,i,tb⟩ := u m
  refine ⟨extension_collection B z g,rt,old,rd,locks,tr,hits,χ,cm,lc,r,p,a,m,i,params,tb,
    ⟨V,q,d,A,am,c,l G g V q⟩,A,am,c,l,?_,f,eq⟩
  intro u
  obtain ⟨x,xv,ne⟩ := obs V q A u
  obtain ⟨σ,sa,j⟩ := l G g V q x xv
  exact ne σ sa j

end MixedBV.Ground.Relative.Native.Signed.Fusion.Collect
end
