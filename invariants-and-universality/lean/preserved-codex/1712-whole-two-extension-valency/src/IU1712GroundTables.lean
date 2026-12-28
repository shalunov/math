import IU1712Comparison
import IU1772CollectExtension
/-! Uniform, ground-selected names. For each ground query name and condition,
choose a single hereditarily valid answer whenever the condition supports
one. The graph and its exact range are ground sets, prior to genericity. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
universe u
namespace IU1712.Pairing
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
open MixedBV.Ground.Relative.Native Signed Fusion Collect
variable {M X R Y x : ZFSet.{u}} {P : InternalForcing M} {G : Set P.Conditions}
  {φ : Sentence} {v : Nat → ZFSet.{u}} {A : Code P}

def Inputs (A : Code P) := sUnion (sUnion A.raw)

def Entry (R : ZFSet.{u}) (τ : ZFSet.{u}) (p : P.Conditions) (σ : ZFSet.{u}) :=
  pair (pair τ p.val) σ ∈ R

structure Registry (A : Code P) (v : Nat → ZFSet.{u}) (φ : Sentence) (R Y : ZFSet.{u}) : Prop where
  graph : R ∈ M
  outputs : Y ∈ M
  unique : Single R
  range : ∀ σ, σ ∈ Y ↔ ∃ τ ∈ Inputs A, ∃ p : P.Conditions, Entry R τ p σ
  sound : ∀ τ (p : P.Conditions) σ, Entry R τ p σ →
    τ ∈ Inputs A ∧ σ ∈ Y ∧ HereditaryName P σ ∧ Force P p (push σ (push τ v)) φ
  total : ∀ τ ∈ Inputs A, ∀ p : P.Conditions,
    (∃ σ ∈ M, HereditaryName P σ ∧ Force P p (push σ (push τ v)) φ) →
    ∃ σ, Entry R τ p σ

theorem registry (B : GroundZF M) (z : CollectionZF M) (ac : ∀ X ∈ M, Indexed M X)
    (A : Code P) (φ : Sentence) (hv : Names P v) : ∃ R Y, Registry A v φ R Y := by
  have W := ground_space P B
  have b := B.basic.checkFragment P
  have xm : Inputs A ∈ M := b.sUnion (b.sUnion A.inside)
  let I := prod (Inputs A) P.carrier
  have im : I ∈ M := W.prod xm P.carrier_mem
  obtain ⟨Z,zm,bound⟩ := collect_forcing B z φ hv xm
  let Q := pairSep (Request M P.carrier P.orderCode v φ) I Z
  have pm : Params M v := fun i => (hv i).1
  have u := (pm.cons P.carrier_mem).cons P.order_mem
  have qm : Q ∈ M := relation W im zm u _
    (requestTest W φ (parameter u 1).up.up (parameter u 0).up.up
      (v := fun _ => v) (fun i => (parameter u (i+2)).up.up) Slot.new.up Slot.new)
  obtain ⟨R,rm,un,good,full⟩ := choose_relation W im (ac Z zm) qm
  let Y := ZFSet.sep (fun σ => ∃ i ∈ I, pair i σ ∈ R) Z
  have t := two im rm
  have ym : Y ∈ M := sep_mem W zm t _ (Test.someIn W (parameter t 0)
    (Test.edge W Slot.new input.up (parameter t 1).up))
  refine ⟨R,Y,rm,ym,un,?_,?_,?_⟩
  · intro σ
    rw [show Y = ZFSet.sep _ Z from rfl,mem_sep]
    constructor
    · rintro ⟨_,i,k,e⟩
      obtain ⟨τ,h,p,r,rfl⟩ := mem_prod.mp k
      exact ⟨_,h,⟨p,r⟩,e⟩
    rintro ⟨τ,_,p,e⟩
    obtain ⟨i,s,_⟩ := rel_pair.mp (good _ _ e)
    exact ⟨s,_,i,e⟩
  · intro τ p σ e
    obtain ⟨i,s,h⟩ := rel_pair.mp (good _ _ e)
    obtain ⟨_,_,c,f⟩ := split_iff.mp h
    exact ⟨(pair_mem_prod.mp i).1,mem_sep.mpr ⟨s,_,i,e⟩,(certified P B (W.down zm s)).mp c,f⟩
  intro τ h p f
  obtain ⟨σ,s,nm,u⟩ := bound _ h p f
  have i : pair τ p.val ∈ I := pair_mem_prod.mpr ⟨h,p.property⟩
  obtain ⟨ρ,_,e⟩ := full _ i _ s (rel_pair.mpr ⟨i,s,split_iff.mpr
    ⟨W.down xm h,W.down P.carrier_mem p.property,(certified P B (W.down zm s)).mpr nm,u⟩⟩)
  exact ⟨ρ,e⟩

/-- An answer read on a refinement in the given generic filter. -/
def ReadEntry (G : Set P.Conditions) (R Y x y : ZFSet.{u}) (q : P.Conditions) :=
  ∃ τ σ : Code P, τ.get G = x ∧ σ.get G = y ∧ σ.raw ∈ Y ∧
    ∃ p ∈ G, P.le p q ∧ Entry R τ.raw p σ.raw

theorem Registry.read (B : GroundZF M) (reg : Registry A v φ R Y)
    (hv : Names P v) (gen : Generic P G) (xa : x ∈ A.get G)
    (ex : ∃ y ∈ extension P G, Holds (extension P G) (push y (push x (readArgs P G v))) φ)
    (q : P.Conditions) (qg : q ∈ G) :
    ∃ y ∈ extension P G, ReadEntry G R Y x y q ∧
      Holds (extension P G) (push y (push x (readArgs P G v))) φ := by
  obtain ⟨τ,_,e,_,rfl⟩ := (mem_val P G _ _).mp xa
  have tm := P.child_mem A.inside e
  have nt := hereditary_child P A.hereditary e
  obtain ⟨y,ym,u⟩ := ex
  obtain ⟨σ,sm,ns,rfl⟩ := (mem_extension P G _).mp ym
  obtain ⟨t,tg,f⟩ := (force_pair B gen φ hv sm ns tm nt).mp u
  obtain ⟨p,pg,pt,pq⟩ := gen.directed tg qg
  obtain ⟨ρ,l⟩ := reg.total τ (child_bound e) p
    ⟨σ,sm,ns,force_mono B φ ((hv.more tm nt).more sm ns) pt f⟩
  obtain ⟨_,h,nr,f'⟩ := reg.sound _ p ρ l
  have m := P.down reg.outputs h
  let a : Code P := ⟨ρ,m,nr⟩
  exact ⟨_,a.mem G,⟨⟨τ,tm,nt⟩,a,rfl,rfl,h,p,pg,pq,l⟩,
    (force_pair B gen φ hv m nr tm nt).mpr ⟨p,pg,f'⟩⟩

theorem Registry.enclose (B : GroundZF M) (reg : Registry A v φ R Y) :
    ∃ C : Code P, ∀ G : Set P.Conditions, Generic P G →
      ∀ x y q, ReadEntry G R Y x y q → y ∈ C.get G := by
  obtain ⟨Z,zm,c,h⟩ := closed_envelope P B reg.outputs
  refine ⟨envelope B P zm c,?_⟩
  rintro G gen _ _ _ ⟨_,σ,_,rfl,m,_⟩
  exact (envelope_get B gen zm c).mpr ⟨_,h _ m σ.hereditary,rfl⟩

end IU1712.Pairing
end
