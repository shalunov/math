import IU1772PlacementBuild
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
include B lbl in
theorem placed (h : Hyp M D L) (z : CollectionZF M) (c : Capacity M n t e) (u : Fits M e D₁)
    (pv : Pow M D₁ Ω) (bm : B₀ ∈ M) (b : IsFunc e (books M D₁ t) B₀) :
    ∃ Z : Code P₀, ReadsTable P₀ (trimTable M (P₀).carrier n t e) Z ∧
      ∃ χ ∈ M, L ∈ χ ∧ Regular M χ ∧ ∃ U : Code P₀,
      ∃ R ∈ M, ∃ Y₀ ∈ M, ∃ S ∈ M,
        ∀ j ∈ e, ∀ K, pair j K ∈ B₀ → ∀ C ∈ Ω, ∃ N : Code P₀,
          N.raw = fiber R Y₀ (pair j (bundle (Ψ j K C A₁))) ∧ N.raw ⊆ R ∧
          (∀ a ∈ prod t t, ∀ p ∈ (A₀).carrier, pair (pair j C) (pair a p) ∈ S ↔
            pair a p ∈ lifted d₀.space P₀ Q₀ n t (heights P₀ B ht N)) ∧
          ∀ G : Set (P₀).Conditions, Generic P₀ G →
            let Np := extension P₀ G
            U.get G = sectionH Np χ ∧ Stable Np χ ∧ TrimRead P₀ G n t e (Z.get G) ∧
            N.get G ∈ sectionH Np χ ∧
            Chain M Np n t (sectionH Np χ) (Z.get G) j (N.get G) (Ψ j K C A₁ ++ [Z.get G]) := by
  have W := d₀.space
  have em := c.upper.tm
  have dn := (d₀.true_labels hi lbl).1
  have high : High n n := fun _ l => larger W d₀.dom dn hi hn c.lower.reg l
  obtain ⟨O,om,o,_⟩ := digits W hn c.lower.reg.1.1 high dn
  obtain ⟨A,am,lang⟩ := fixed_language W om o
  obtain ⟨Z,read,r⟩ := prepared_rows d₀ hi lbl B h
  have rd : ∀ G : Set (P₀).Conditions, Generic P₀ G → TrimRead P₀ G n t e (Z.get G) :=
    fun _ g => (r _ g).2.2.2.2.1
  have empty : (∅ : ZFSet.{u}) ∈ books M D₁ t := empty_book W ht
  obtain ⟨χ,cm,lc,rχ,ic,U,p⟩ := uniform_height d₀ hi lbl B hn ht hy h z empty Z rd
  have a₁ : bundle A₁ ∈ M := bundle_mem W (ground_inputs d₀ hi lbl hn ht hy empty)
    (empty_mem W ht)
  have hm : H₀ ∈ M := host_mem W ht (A₀).carrier_mem
  obtain ⟨E₀,m,w⟩ := envelope W ht em a₁ (A₀).order_mem hm u.1 pv
  obtain ⟨R,rm,Y₀,ym,H,l,q⟩ := channels B W h (site_index d₀ hi h) Q₀ om o am hn ht em m
    ic rχ.1.1 U Z (fun _ g => (p _ g).1)
  refine ⟨Z,read,χ,cm,lc,rχ,U,R,rm,Y₀,ym,_,
    place_mem W ht em pv.1 (A₀).carrier_mem a₁ (A₀).order_mem hm bm l,?_⟩
  intro j je K ik C k
  have km := (pair_mem_prod.mp (b.1 ik)).2
  obtain ⟨N,d,s,y,a⟩ := q _ je _ (w j je K km C k)
  refine ⟨N,d,s,fun _ m _ v => (place_iff W ht em pv.1 a₁ (A₀).order_mem hm
    (books_iff.mp km).2.1 b je ik k (pair_mem_prod.mpr ⟨m,v⟩)).trans (y _ m _ v),?_⟩
  intro G g Np
  have W' := generic_space B g
  have sub := ground_subset_extension P₀ (B.basic.checkFragment P₀) g
  obtain ⟨rt,_,hits,tr⟩ := stationary d₀ hi lbl g B h (rd _ g)
  obtain ⟨eq,st,idx,tb,f⟩ := p _ g
  obtain ⟨cc,ss⟩ := (pv.2 _).mp k
  have m := growing_params d₀ hi lbl hn ht hy c u sub st lc je km cc ss f
  have ex := chain_exists W' (sub om) o (lang _ W' sub)
    (arithmetic d₀ hi lbl g B h rt) st (rχ.1.1.1 _ lc _ lbl.2.1)
    idx tb tr hits je (Z.mem G) (sub (W.down em je)) m
  have y := a G g
  rw [eq] at y
  obtain ⟨nu,good⟩ := y ex
  have row : ∀ v ∈ t, pair j v ∈ Z.get G → Cof M v n ∧ Cof Np v n :=
    fun _ vt y => ⟨(((rd G g).2 j je _ vt).mp y).1,tr j je _ vt y⟩
  exact ⟨eq,st,rd G g,nu,quality_chain W' o (sub om) (lang _ W' sub) idx.1 rt.1.1
    row (fun _ => contains_more) good⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Placement
end
