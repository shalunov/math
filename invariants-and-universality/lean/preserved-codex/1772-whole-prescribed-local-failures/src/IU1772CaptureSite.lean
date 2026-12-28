import IU1772CaptureUnique
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Capture
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀

local notation "A₁" => fixed (e := e) d₀ hi hn ht hy ∅
local notation "H₀" => host M t (InternalForcing.carrier A₀)
local notation "Ψ" => enlarged M t (InternalForcing.orderCode A₀) H₀
local notation "D₁" => raw M (InternalForcing.carrier A₀) n t e
include lbl B in
theorem capture_matrices (h : Hyp M D L) (z : CollectionZF M) :
    ∃ B₀ ∈ M, Book.Scheduled e (books M D₁ t) B₀ ∧
      ∃ R ∈ M, ∃ Ω Γ, ∃ d : Iteration A₀ n t e R B₀ Ω Γ,
        let Q := Prefix.stage d d.em
        Fits M e Q.carrier ∧ (∀ a ∈ (A₀).carrier, pair a ∅ ∈ Q.carrier) ∧
        ClosedAt Q n ∧
        ∃ H U : Code Q, ReadsTable Q (pull M (prod t t) Q.carrier H₀) H ∧
          (∀ G : Set Q.Conditions, Generic Q G → U.get G = openGraph t (H.get G) ∧
            Simple t (U.get G)) ∧
          ∀ K ∈ books M Q.carrier t, ∃ j, ∃ je : j ∈ e, pair j K ∈ B₀ ∧
            let C := Prefix.stage d (d₀.space.down d.em je)
            K ⊆ prod (prod t t) C.carrier ∧
            ∃ Ng A : Code Q, ReadsTable Q (guest M t C.carrier K) Ng ∧
              ∀ G : Set Q.Conditions, Generic Q G →
                Decodes Q t K G (openGraph t (Ng.get G)) ∧
                ∀ X, Decodes Q t K G X →
                  Relative.Induced (extension Q G) t X t (U.get G) (A.get G) := by
  obtain ⟨b,bm,bk,r,rm,Ω,Γ,d,f,m,cl,H,U,rh,ru,all⟩ :=
    scheduled_embeddings d₀ hi lbl B hn ht hy h z
  obtain ⟨c,_,_,_,w,_⟩ := bank_size d₀ hi lbl hn ht hy h
  refine ⟨_,bm,bk,_,rm,Ω,Γ,d,f,m,cl,H,U,rh,ru,?_⟩
  intro K k
  obtain ⟨j,je,jk,s⟩ := locate d h c w k
  obtain ⟨Ng,A,read,q⟩ := all j je K jk
  refine ⟨j,je,jk,s,Ng,A,read,?_⟩
  intro G g
  obtain ⟨_,_,simple,p,m⟩ := q G g
  have a : Decodes (Prefix.stage d d.em) t K G (openGraph t (Ng.get G)) := by
    refine ⟨simple,?_⟩
    intro x hx y hy l
    have ne : x ≠ y := fun e => by subst x;exact mem_irrefl _ l
    rw [openGraph,rel_pair,and_iff_right hx,and_iff_right hy,and_iff_right ne,p x hx y hy l]
    exact read_trace _ _ s
  refine ⟨a,?_⟩
  intro X x
  rw [unique _ c.upper.reg.1.1 x a]
  exact m
end MixedBV.Ground.Relative.Native.Signed.Fusion.Capture
end
