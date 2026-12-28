import ExactPublic
import ExactRange

/-! §17.7.3. Freeze the ground row, the common native preparation and the
two ground maps. The final application is parametrized only by the
§17.7.2 owner's actual family and its outstanding interpretation facts. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
universe u
namespace ClosedSites.Shared
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Model
open scoped Classical
variable {M D L V S T E J a b i j k r x y z f g X Y : ZFSet.{u}} {δ : Ordinal.{u}}
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open Ordinal Order
local notation "Ω" => ord ω
variable {α β : Ordinal.{u}} {C : Set (Set.Iic δ)}


theorem generate (B : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M)
    (hyp : Hyp M D L) (nf : ¬ Fixed M L)
    (hv : V ∈ M) (scale : Scale M D L V) :
    ∃ a b U T E J X Y I A R H, IndexData M L a b ∧ Wide b L U ∧
      (Wide b L V → U = V) ∧ Data M D L U T E J X Y ∧
      GroundMaps M D I A R H ∧
      (∀ S ∈ I, Table M D L U S T E (selected D L T S)) ∧
      (∀ c ∈ A, ∃ F : System (Points D.rank c), CodedSystem M F ∧
        siteSet (unionSites F) ∈ I ∧ pair (siteSet (unionSites F)) c ∈ R) := by
  have W := spaceFrom B down hyp.index
  obtain ⟨R₀,I,roster⟩ := W.roster hyp.index hyp.bound
  obtain ⟨a,b,U,T,E,J,X,Y,ix,_,large,same,d,_,tables⟩ :=
    ground_generator B down hyp nf roster ((roster.rows.2 _).mpr ⟨hv,scale⟩)
  obtain ⟨δ,rfl⟩ := (show ∃ δ, D = ord δ from ⟨_,(rank_code hyp.cf.1).symm⟩)
  obtain ⟨A,R,H,m⟩ := ground_maps hyp d roster.choices
  refine ⟨a,b,U,T,E,J,X,Y,I,A,R,H,ix,large,same,d,m,tables,?_⟩
  intro c ca
  rw [show (ord δ).rank = δ from ord_unique (rank_code (ordinal_code _))]
  have h := (m.closed _).mp ca
  have eq := encode_points h.2.1
  have hc : GroundClosed M (Points δ c) := ground_code.mpr (eq.symm ▸ h)
  obtain ⟨F,sys⟩ := collect_ladders d.space hyp d.scale hc
  let S := from_ladders d.space d.dom F sys.1
  refine ⟨F,sys,(roster.choices.2 _).mpr S.property,(m.read S c).mpr ?_⟩
  have hit : accumulation (decode S) = Points δ c :=
    (congrArg accumulation (decoded_union d.space d.dom F sys.1)).trans
      (reconstruct (admissible d.space (code_mem d.space hyp.index (width hyp d.scale)) hc) F)
  exact (congrArg closedSet hit).trans eq

/-- Ground objects are produced before the family. The arguments after
them use the owner's exact P, G and table outputs. No membership model
or forcing family is constructed by this reduction. -/
theorem owner_handoff (B : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M)
    (hyp : Hyp M D L) (nf : ¬ Fixed M L)
    (hv : V ∈ M) (scale : Scale M D L V) :
    ∃ a b U T E J X Y I A R H, IndexData M L a b ∧ Wide b L U ∧
      (Wide b L V → U = V) ∧ Data M D L U T E J X Y ∧ GroundMaps M D I A R H ∧
      (∀ S ∈ I, Table M D L U S T E (selected D L T S)) ∧
      (∀ c ∈ A, ∃ F : System (Points D.rank c), CodedSystem M F ∧
        siteSet (unionSites F) ∈ I ∧ pair (siteSet (unionSites F)) c ∈ R) ∧
      ∀ (P : Input M D → InternalForcing M)
        (G : ∀ S, Set (P S).Conditions), (∀ S, Generic (P S) (G S)) →
      ∀ (T' E' J' : Input M D → ZFSet.{u}),
        (∀ S, Table M D L U S.val (T' S) (E' S) (J' S)) →
        (∀ S, ¬ Forbidden B (P S) (G S)) →
        (∀ S, Display (extension (P S) (G S)) D U (J' S)) →
        ActualRange B D L U a b T E I A R H P G := by
  obtain ⟨a,b,U,T,E,J,X,Y,I,A,R,H,ix,large,same,d,m,tab,inverse⟩ :=
    generate B down hyp nf hv scale
  refine ⟨a,b,U,T,E,J,X,Y,I,A,R,H,ix,large,same,d,m,tab,inverse,?_⟩
  intro P G gen T' E' J' t safe shown
  refine actual_range B hyp d ix large m P G gen safe ?_
  intro S
  rw [(tables_equal d.scale (ground_table d S) (t S)).2.2]
  exact shown S

end ClosedSites.Shared
end
