import ActualReals1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative
variable {P Q R : InternalForcing M} {X k : ZFSet.{u}}

def ProjectRead (P R : InternalForcing M) (X : ZFSet.{u})
    (π : Set R.Conditions → Set P.Conditions) (σ : ZFSet.{u}) :=
  σ ∈ M ∧ HereditaryName R σ ∧ ∀ {G : Set R.Conditions}, Generic R G →
    val R G σ ∈ extension R G ∧ IsFunc X digits (val R G σ) ∧
    ∀ z, z ∈ val R G σ ↔ ∃ p ∈ π G, z ∈ p.val

theorem projected (B : GroundZF M) (h : IsCohen M X k P) (hk : k ∈ M)
    (hi : ClosedSucc k) (hx : X ∈ M) (hb : digits.{u} ∈ M)
    (π : Set R.Conditions → Set P.Conditions) (hg : ∀ G, Generic R G → Generic P (π G))
    (σ : ZFSet.{u}) (hm : σ ∈ M) (hn : HereditaryName R σ)
    (read : ∀ G, Generic R G → val R G σ ⊆ prod X digits ∧ ∀ z ∈ prod X digits,
      z ∈ val R G σ ↔ ∃ p ∈ π G, z ∈ p.val) :
    ProjectRead P R X π σ := by
  refine ⟨hm,hn,fun {G} g => ⟨(mem_extension R G _).mpr ⟨_,hm,hn,rfl⟩,?_⟩⟩
  have sel := read G g
  have rd (z) : z ∈ val R G σ ↔ ∃ p ∈ π G, z ∈ p.val := by
    refine ⟨fun hz => (sel.2 _ (sel.1 hz)).mp hz,fun hz => (sel.2 _ ?_).mpr hz⟩
    obtain ⟨p,_,h'⟩ := hz
    obtain ⟨d,hd,hf⟩ := h.typed p
    obtain ⟨a,ha,b,hb',rfl⟩ := mem_prod.mp (hf.1 h')
    exact pair_mem_prod.mpr ⟨hd ha,hb'⟩
  exact ⟨generic_function (hg G g) Subtype.val (IsCohen.typed h)
    (fun p q => (h.order p q).mp) (IsCohen.total B h hk hi hx hb (hg G g)) rd,rd⟩

theorem project_left (B : GroundZF M) (h : IsCohen M X k P) (hk : k ∈ M)
    (hi : ClosedSucc k) (hx : X ∈ M) (hb : digits.{u} ∈ M)
    (u : IsProduct P Q R) : ∃ σ, ProjectRead P R X u.left σ := by
  obtain ⟨σ,_,hm,_,hn,_,rd⟩ := product_names B u ((ground_space R B).prod hx hb)
  have gb := (B.basic.checkFragment R).toGroundBase
  exact ⟨σ,projected B h hk hi hx hb u.left (fun _ g => (u.project gb g).1) σ hm hn
    (fun _ g => ⟨(rd g).1,fun z hz => ((rd g).2.2 z hz).1⟩)⟩

theorem project_right (B : GroundZF M) (h : IsCohen M X k Q) (hk : k ∈ M)
    (hi : ClosedSucc k) (hx : X ∈ M) (hb : digits.{u} ∈ M)
    (u : IsProduct P Q R) : ∃ σ, ProjectRead Q R X u.right σ := by
  obtain ⟨_,σ,_,hm,_,hn,rd⟩ := product_names B u ((ground_space R B).prod hx hb)
  have gb := (B.basic.checkFragment R).toGroundBase
  exact ⟨σ,projected B h hk hi hx hb u.right (fun _ g => (u.project gb g).2) σ hm hn
    (fun _ g => ⟨(rd g).2.1,fun z hz => ((rd g).2.2 z hz).2⟩)⟩

def RealBank (R : InternalForcing M) (k σ : ZFSet.{u}) :=
  ∀ {G : Set R.Conditions}, Generic R G → Bank (extension R G) k (val R G σ)

theorem projected_bank (B : GroundZF M) (h : IsCohen M (prod k omega) omega P)
    (hw : omega ∈ M) (hk : k ∈ M) (π : Set R.Conditions → Set P.Conditions)
    (hg : ∀ G, Generic R G → Generic P (π G))
    {σ} (rd : ProjectRead P R (prod k omega) π σ) :
    RealBank R k σ := by
  intro G g
  obtain ⟨hm,hf,read⟩ := rd.2.2 g
  have st := stock_in_extension R g B.basic
  exact bank (generic_space B g) (st hk) (st hw) hm hf (split_generic B hw hk h (hg G g) read)

theorem coincide {σ τ} {π : Set R.Conditions → Set P.Conditions}
    (h : ProjectRead P R X π σ) (k : GenericFunction P X τ)
    {G : Set R.Conditions} (g : Generic R G) (f : Generic P (π G)) :
    val R G σ = val P (π G) τ :=
  ZFSet.ext fun z => ((h.2.2 g).2.2 z).trans ((k.2.2 f).2.2 z).symm

end IU1634.Internal
