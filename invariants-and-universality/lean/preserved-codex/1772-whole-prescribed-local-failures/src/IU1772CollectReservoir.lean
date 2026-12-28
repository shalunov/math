import IU1772CollectSchema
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


theorem closed_envelope (P : InternalForcing M) (B : GroundZF M) (bm : b ∈ M) :
    ∃ A ∈ M, ClosedNames P.carrier A ∧ ∀ σ ∈ b, HereditaryName P σ → σ ∈ A := by
  obtain ⟨T,tm,bt,tr⟩ := transitiveCover P (B.basic.checkFragment P) bm
  obtain ⟨A,am,k⟩ := cut P B tm (.cert (.const P.carrier_mem) .arg)
  have incl {σ} (q : σ ∈ T) (l : HereditaryName P σ) : σ ∈ A :=
    (k _).mpr ⟨q,(certified P B (P.down tm q)).mpr l⟩
  refine ⟨A,am,?_,fun _ h n => incl (tr _ bt _ h) n⟩
  intro ρ ra e l
  obtain ⟨rt,c⟩ := (k ρ).mp ra
  obtain ⟨σ,p,rfl,n⟩ := (hereditaryName_iff P _).mp
    ((certified P B (P.down tm rt)).mp c) _ l
  have st := tr _ (tr _ (tr _ rt _ l) _ (mem_insert _ _)) _ (mem_singleton.mpr rfl)
  exact ⟨σ,incl st n,_,p.property,rfl⟩

def readArgs (P : InternalForcing M) (G : Set P.Conditions) (v : Nat → ZFSet.{u}) :=
  fun i => val P G (v i)

theorem force_pair (B : GroundZF M) (gen : Generic P G)
    (φ : Sentence) {v : Nat → ZFSet.{u}} (hv : Names P v)
    (sm : σ ∈ M) (ns : HereditaryName P σ) (tm : τ ∈ M) (nt : HereditaryName P τ) :
    Holds (extension P G) (push (val P G σ) (push (val P G τ) (readArgs P G v))) φ ↔
    ∃ p ∈ G, Force P p (push σ (push τ v)) φ := by
  rw [← forcing_truth B gen φ ((hv.more tm nt).more sm ns)]
  have e : push (val P G σ) (push (val P G τ) (readArgs P G v)) =
      fun i => val P G (push σ (push τ v) i) := by
    funext i
    match i with
    | 0 | 1 | _+2 => rfl
  rw [e]

def Captures (P : InternalForcing M) (a : Code P) (v : Nat → ZFSet.{u})
    (φ : Sentence) (A : ZFSet.{u}) :=
  ∀ G : Set P.Conditions, Generic P G → ∀ x ∈ a.get G,
    (∃ y ∈ extension P G, Holds (extension P G) (push y (push x (readArgs P G v))) φ) →
      ∃ σ ∈ A, Holds (extension P G) (push (val P G σ) (push x (readArgs P G v))) φ

theorem reservoir (B : GroundZF M) (h : CollectionZF M) (a : Code P)
    (φ : Sentence) {v : Nat → ZFSet.{u}} (hv : Names P v) :
    ∃ A ∈ M, ClosedNames P.carrier A ∧ Captures P a v φ A := by
  have b := B.basic.checkFragment P
  obtain ⟨Y,ym,k⟩ := collect_forcing B h φ hv (b.sUnion (b.sUnion a.inside))
  obtain ⟨A,am,c,l⟩ := closed_envelope P B ym
  refine ⟨A,am,c,?_⟩
  rintro G gen x xa ⟨y,m,r⟩
  obtain ⟨τ,p,e,_,rfl⟩ := (mem_val P G _ _).mp xa
  have tm := P.child_mem a.inside e
  have nt := hereditary_child P a.hereditary e
  obtain ⟨σ,sm,ns,rfl⟩ := (mem_extension P G _).mp m
  obtain ⟨q,g,u⟩ := (force_pair B gen φ hv sm ns tm nt).mp r
  obtain ⟨ρ,ry,nr,w⟩ := k _ (child_bound e) q ⟨σ,sm,ns,u⟩
  exact ⟨ρ,l ρ ry nr,(force_pair B gen φ hv (P.down ym ry) nr tm nt).mpr ⟨q,g,w⟩⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Collect
end
