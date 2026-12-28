import IU1772PlacementGuest
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Placement
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor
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

local notation "A₁" => fixed (e := e) d₀ hi hn ht hy ∅
local notation "H₀" => host M t (InternalForcing.carrier A₀)
local notation "Ψ" => enlarged M t (InternalForcing.orderCode A₀) H₀
local notation "D₁" => raw M (InternalForcing.carrier A₀) n t e

include lbl B in
theorem signed_iteration (h : Hyp M D L) (z : CollectionZF M) :
    ∃ B₀ ∈ M, Book.Scheduled e (books M D₁ t) B₀ ∧
      ∃ Z : Code P₀, ReadsTable P₀ (trimTable M (P₀).carrier n t e) Z ∧
      ∃ χ ∈ M, L ∈ χ ∧ Regular M χ ∧ ∃ U : Code P₀,
      ∃ R ∈ M, ∃ Y₀ ∈ M, ∃ S ∈ M, ∃ Ω Γ, ∃ d : Iteration A₀ n t e S B₀ Ω Γ,
        let Q := Prefix.stage d d.em
        Fits M e Q.carrier ∧
        (∀ a ∈ (A₀).carrier, pair a ∅ ∈ Q.carrier) ∧
        (∀ s (sm : s ∈ M), OrdinalSet s → s ⊆ e → ClosedAt (Prefix.stage d sm) n) ∧
        (∀ G : Set Q.Conditions, Generic Q G → ∀ s (sm : s ∈ M), OrdinalSet s → s ⊆ e →
          Generic (Prefix.stage d sm) (Prefix.trace (Prefix.stage d sm) Q G)) ∧
        ∀ j (je : j ∈ e), ∀ K, pair j K ∈ B₀ →
          let C := Prefix.stage d (d₀.space.down d.em je)
          let F := guest M t C.carrier K
          let H := pull M (prod t t) C.carrier H₀
          let W := wire M (prod t t) C.carrier S j
          ∃ N : Code P₀, N.raw = fiber R Y₀ (pair j (bundle (Ψ j K C.carrier A₁))) ∧
            N.raw ⊆ R ∧ W = pull M (prod t t) C.carrier
              (lifted d₀.space P₀ Q₀ n t (heights P₀ B ht N)) ∧
            (∀ G : Set (P₀).Conditions, Generic P₀ G →
              let Np := extension P₀ G
              U.get G = sectionH Np χ ∧ Stable Np χ ∧ TrimRead P₀ G n t e (Z.get G) ∧
              N.get G ∈ sectionH Np χ ∧ Chain M Np n t (sectionH Np χ)
                (Z.get G) j (N.get G) (Ψ j K C.carrier A₁ ++ [Z.get G])) ∧
            ∃ Nw Ng Nh : Code C, ReadsTable C W Nw ∧ ReadsTable C F Ng ∧ ReadsTable C H Nh ∧
              ∀ G : Set C.Conditions, Generic C G →
                let Ga := baseFilter A₀ C G
                let Gp := front d₀.space P₀ Q₀ Ga
                Generic A₀ Ga ∧ Generic P₀ Gp ∧ ReflexiveGraph t (Ng.get G) ∧
                (∀ x ∈ t, ∀ y ∈ t, x ∈ y →
                  (pair x y ∈ Ng.get G ↔ ∃ p ∈ G, pair (pair x y) p.val ∈ K)) ∧
                (∀ a ∈ prod t t, a ∈ Nh.get G ↔ ∃ p ∈ Ga, HostBit M a p.val) ∧
                (∀ x ∈ t, ∀ z ∈ t, (∃ p ∈ G, One M C.carrier C.orderCode W t p.val (image x z)) ↔
                  x ∈ z ∧ ∃ s ∈ t, Index M n t x s ∧ TraceAt (extension P₀ Gp) t (N.get Gp) s z) ∧
                ∀ x ∈ t, ∀ y ∈ t, ∀ z ∈ t, ∀ w ∈ t, (∃ p ∈ G,
                  Two M C.carrier C.orderCode F H t p.val (image x z) (image y w)) ↔
                    (x = y ↔ z = w) ∧ (pair x y ∈ Ng.get G ↔ pair z w ∈ Nh.get G) := by
  have W := d₀.space
  obtain ⟨c,_,_,_,u,_,_,b,bm,k⟩ := bank_size d₀ hi lbl hn ht hy h
  obtain ⟨Ω,pv⟩ := W.power u.1
  obtain ⟨Z,rd,χ,cm,lc,r,U,R,rm,Y₀,ym,S,sm,w⟩ :=
    placed d₀ hi lbl B hn ht hy h z c u pv bm k.1
  have iv := Indexed.power W h (indexed_below W (c.index W) u.1 u.2) pv
  obtain ⟨Γ,gm,g⟩ := produce W c.upper.tm c.upper.rt.1.1 u.1 pv iv ht (A₀).order_mem sm
    bm (books_mem W u.1 ht) k.1 (host_mem W ht (A₀).carrier_mem)
  have d : Iteration A₀ n t e S b Ω Γ :=
    ⟨W,hn,ht,c.upper.tm,c.lower.reg,c.upper.rt.1.1,sm,bm,k,pv,gm,g⟩
  have dn := (d₀.true_labels hi lbl).1
  have p := (prefix_closed d₀ hi lbl hn ht hy h).2
  have s : e ⊆ e := fun _ a => a
  refine ⟨_,bm,k,Z,rd,χ,cm,lc,r,U,R,rm,Y₀,ym,S,sm,Ω,Γ,d,
    u.sub W d.em (Prefix.stage d d.em).carrier_mem (bounded d),
    fun _ a => stage_zero d dn (d.reg.1.1.sub dn) d.em s a,
    fun _ m o z => Prefix.closure d h c p m o z,
    fun _ g _ m o z => Prefix.generic d m s d.ord o z g,?_⟩
  intro j je K ik C F H V'
  obtain ⟨N,q,m,l,a⟩ := w j je K ik C.carrier ((pv.2 _).mpr ⟨C.carrier_mem,bounded d⟩)
  have eq := wire_eq W (A₀).carrier_mem (short_ground d) (bounded d (im := W.down d.em je)) l
  exact ⟨N,q,m,eq,a,read_pair W B P₀ Q₀ ht hn d je ik N eq⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Placement
end
