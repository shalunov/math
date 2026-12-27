import IU1772CoverageIntersections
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

/-! Transport the one family of all e trimmed rows through the
front projection, the signed prefix, and the tagged product. -/

theorem front_name (W : Space M) (P Q : InternalForcing M) (B : GroundZF M)
    (hx : X ∈ M) (hk : K ∈ M) (sub : K ⊆ prod X P.carrier)
    {Z : Code P} (rd : ReadsTable P K Z) :
    let A := together W P Q
    ∃ R : Code A, ReadsTable A (pull M X A.carrier K) R ∧
      ∀ G : Set A.Conditions, Generic A G → R.get G = Z.get (front W P Q G) := by
  intro A
  obtain ⟨R,r⟩ := reify A B hx (pull_mem W hx A.carrier_mem hk) rel_sub
  refine ⟨R,r,?_⟩
  intro G hG
  apply ZFSet.ext
  intro x
  rw [r hG,rd (front_generic W P Q hG)]
  by_cases m : x ∈ X
  · exact pull_read W P Q m
  constructor
  · rintro ⟨_,_,k⟩
    exact (m (rel_pair.mp k).1).elim
  · rintro ⟨_,_,k⟩
    exact (m (pair_mem_prod.mp (sub k)).1).elim

variable {S : ZFSet.{u}}

variable (d : Data M D L V T E J X Y) (hi : i ∈ D) (l : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d) hi
include l

theorem row_names (B : GroundZF M) (hs : S ∈ M) (sub : S ⊆ D) (out : i ∉ S)
    (Q : InternalForcing M) (s : Inputs (together d.space P₀ Q) n t j U F H) :
    let b := joined d.bank hs sub hi out s.next
    ∃ Z : Code P₀, ∃ Y : Code b.forcing,
      ReadsTable P₀ (trimTable M (P₀).carrier n t e) Z ∧
      ∀ G : Set b.forcing.Conditions, Generic b.forcing G →
        let Gs := decoded d.bank hs sub hi out s.next G
        let Ga := s.prefixFilter Gs
        let Gp := front d.space P₀ Q Ga
        Y.get G = Z.get Gp ∧ TrimRead P₀ Gp n t e (Y.get G) ∧
        LockedIntersections M n t e (Y.get G) := by
  intro b
  have W := d.space
  have hn := W.down d.bound l.1
  have ht := W.down d.bound l.2.1
  have he := W.down d.bound l.2.2.1
  have xe := W.prod he ht
  have hm := trimTable_mem W (P₀).carrier_mem hn ht he
  have m := pull_mem W xe (together W P₀ Q).carrier_mem hm
  obtain ⟨Z,rd⟩ := reify P₀ B xe hm rel_sub
  obtain ⟨R,ra,ea⟩ := front_name W P₀ Q B xe hm rel_sub rd
  obtain ⟨Zs,rs,es⟩ := s.prefix_name B xe m rel_sub ra
  obtain ⟨Zb,_,eb⟩ := site_name d.bank hs sub hi out s.next B xe
    (pull_mem W xe s.next.carrier_mem m) rel_sub rs
  refine ⟨Z,Zb,rd,?_⟩
  intro G hG Gs Ga Gp
  have gs := decoded_generic d.bank hs sub hi out s.next hG
  have ga := s.generic gs
  have gp := front_generic W P₀ Q ga
  have eq : Zb.get G = Z.get Gp := (eb G hG).trans ((es Gs gs).trans (ea Ga ga))
  have h := trimTable_read W ht he gp rd
  rw [eq]
  exact ⟨rfl,h,old_intersections d hi l gp h⟩

end MixedBV.Ground.Relative.Native.Signed
end
