import ExactMap
import ExactFamily

/-! The literal membership code of the spectrum, using a strict union of
the entries before the model ordinal. The ground graph is fixed before
any choice of the owner's product family or filters. -/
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

variable {I A R H J₀ : ZFSet.{u}}

def cut (L V p : ZFSet.{u}) :=
  ZFSet.sep (fun y => ∃ j ∈ p, ∃ t ∈ L, pair j t ∈ V ∧ y ∈ t) L

def siteSpectrum (N D L V : ZFSet.{u}) :=
  ZFSet.sep (fun p => Limit p ∧ MoreThanOne N .valency (cut L V p)) (through D)

theorem limit_code : Limit (ord α) ↔ IsSuccLimit α := by
  constructor
  · rintro ⟨⟨x,hx,_⟩,h⟩
    obtain ⟨a,ha,_⟩ := element hx
    apply Reaches.limit (T := Set.Iio α)
    refine reaches_iff.mpr ⟨bot_le.trans_lt ha,?_⟩
    intro t ht
    obtain ⟨y,hy,ty⟩ := h _ (order_code.mpr ht)
    obtain ⟨u,hu,rfl⟩ := element hy
    exact ⟨u,hu,order_code.mp ty,hu⟩
  · intro h
    refine ⟨⟨_,order_code.mpr h.pos,rfl⟩,?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := element hx
    exact ⟨_,order_code.mpr (h.succ_lt ha),order_code.mpr (lt_succ a)⟩

theorem spectrum_code (N L V : ZFSet.{u}) (δ : Ordinal.{u}) :
    siteSpectrum N (ord δ) L V = closedSet (spectrum N L V δ) := by
  ext p
  rw [siteSpectrum,ZFSet.mem_sep]
  constructor
  · rintro ⟨hp,lim,v⟩
    obtain ⟨i,rfl⟩ := through_iff.mp hp
    have h := limit_code.mp lim
    exact (set_decode _ _).mpr ⟨h.pos,h,v⟩
  · intro h
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp h
    exact ⟨through_iff.mpr ⟨i.val,rfl⟩,limit_code.mpr i.property.2.1,i.property.2.2⟩

def atSites (D S : ZFSet.{u}) := {i : D.rank.ToType | ord (position i) ∈ S}

def ActualRange (B : GroundZF M) (D L V a b T E I A R H : ZFSet.{u})
    (P : Input M D → InternalForcing M) (G : ∀ S, Set (P S).Conditions) :=
  let N := fun S => extension (P S) (G S)
  let sp := fun S => siteSpectrum (N S) D L V
  (∀ S, Preserves M (N S) ∧ Scale (N S) D L V ∧
    Table (N S) D L V S.val T E (selected D L T S.val) ∧
    Parameters B (P S) (G S) D L a b V S.val T E (selected D L T S.val) ∧
    Reads (P S) B (G S) ∧ Values (N S) L V (selected D L T S.val) (atSites D S.val) ∧
    Old B (P S) (G S) I ∧ Old B (P S) (G S) A ∧ Old B (P S) (G S) R ∧
    Old B (P S) (G S) H ∧ Old B (P S) (G S) (sp S) ∧
    ∀ c, pair S.val c ∈ R ↔ sp S = c) ∧
  (∀ S c, pair c S.val ∈ H → sp S = c) ∧
  (∀ c, (∃ S, sp S = c) ↔ c ∈ M ∧ ClosedCode M D c) ∧
  (∀ c ∈ A, ∃ S, sp S = c ∧ ∃ F : System (Points D.rank c),
    CodedSystem M F ∧ LadderNames B (P S) (G S) F ∧ S.val = siteSet (unionSites F))

theorem actual_range (B : GroundZF M) (hyp : Hyp M D L) (d : Data M D L V T E J₀ X Y)
    (ix : IndexData M L a b) (wide : Wide b L V) (m : GroundMaps M D I A R H)
    (P : Input M D → InternalForcing M) (G : ∀ S, Set (P S).Conditions)
    (gen : ∀ S, Generic (P S) (G S)) (safe : ∀ S, ¬ Forbidden B (P S) (G S))
    (shown : ∀ S, Display (extension (P S) (G S)) D V (selected D L T S.val)) :
    ActualRange B D L V a b T E I A R H P G := by
  obtain ⟨δ,rfl⟩ := (show ∃ δ, D = ord δ from ⟨_,(rank_code hyp.cf.1).symm⟩)
  have rankD : (ord δ).rank = δ := ord_unique (rank_code (ordinal_code _))
  let N := fun S => extension (P S) (G S)
  let sp := fun S => siteSpectrum (N S) (ord δ) L V
  have all := apply_shared B hyp d ix wide P G gen safe shown
  have read (S) : sp S = closedSet (accumulation (decode S)) :=
    (spectrum_code _ _ _ δ).trans (congrArg closedSet (all.1 S).2.2.2.2.2.1.2)
  have graph (S c) : pair S.val c ∈ R ↔ sp S = c :=
    (m.read S c).trans (by rw [read])
  refine ⟨?_,fun S c k => (graph S c).mp (m.right c S.val k),?_,?_⟩
  · intro S
    obtain ⟨pre,row,tab,pars,reads,⟨values,_⟩,_⟩ := all.1 S
    have code := (raw_ground hyp d (sp S)).mp ⟨S,(read S).symm⟩
    refine ⟨pre,row,tab,pars,reads,?_,old B (gen S) m.choices.1,old B (gen S) m.codomain,
      old B (gen S) m.map_mem,old B (gen S) m.section_mem,old B (gen S) code.1,graph S⟩
    unfold atSites
    rw [rankD]
    exact values
  · intro c
    exact (exists_congr fun S => (show sp S = c ↔ closedSet (accumulation (decode S)) = c
      from by rw [read])).trans (raw_ground hyp d c)
  · intro c ca
    rw [rankD]
    have h := (m.closed c).mp ca
    have eq := encode_points h.2.1
    have hc : GroundClosed M (Points δ c) := ground_code.mpr (eq.symm ▸ h)
    obtain ⟨F,S,hs,system,names,hit⟩ := all.2.1 _ hc
    exact ⟨S,(spectrum_code _ _ _ δ).trans ((congrArg closedSet hit).trans eq),
      F,system,names,hs⟩

end ClosedSites.Shared
end
