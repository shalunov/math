import PackedGrid1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {I V X J E H F Y D : ZFSet.{u}}
include U in
theorem move_function (im : I ∈ M) (xm : X ∈ M) (vm : V ∈ M) (em : E ∈ M) (hm : H ∈ M)
    (e : Injects I X E) (h : IsFunc I V H) (z : ∅ ∈ V) :
    ∃ T ∈ M, IsFunc X V T ∧ ∀ i x, pair i x ∈ E → ∀ a, pair x a ∈ T ↔ pair i a ∈ H := by
  let L := relation X V (fun x a => ∃ i ∈ I, pair i x ∈ E ∧ pair i a ∈ H)
  have w := (two em hm).cons im
  have t := (w.cons vm).cons xm
  have lm : L ∈ M := relation_mem U xm vm w (by space_def U t)
  obtain ⟨T,m,f,s,_⟩ := pad_func U xm vm lm (fun _ t => (mem_sep.mp t).1) (by
    intro x a b k l
    obtain ⟨_,_,_,_,q,r⟩ := rel_mem.mp k
    obtain ⟨_,_,_,_,q',r'⟩ := rel_mem.mp l
    exact func_single h r (e.2 _ _ _ q' q ▸ r')) z
  refine ⟨_,m,f,?_⟩
  intro i x t a
  obtain ⟨u,k⟩ := pair_mem_prod.mp (e.1.1 t)
  have hit {v} (l : pair i v ∈ H) : pair x v ∈ T :=
    s (rel_mem.mpr ⟨k,(pair_mem_prod.mp (h.1 l)).2,i,u,t,l⟩)
  obtain ⟨v,o,_⟩ := h.2 _ u
  exact ⟨fun p => func_single f (hit o) p ▸ o, fun r => hit r⟩

def EncodedCell (V J F L R : ZFSet.{u}) (test : ZFSet.{u} → Prop) (n x y : ZFSet.{u}) :=
  ∃ k ∈ omega, ∃ t ∈ V, pair (pair x (pair n k)) t ∈ J ∧
    ∃ u ∈ V, ∃ v ∈ V, pair t u ∈ L ∧ pair y v ∈ R ∧ ∃ a ∈ V, pair (pair u v) a ∈ F ∧ test a

def PackedGuest (N V J F Y : ZFSet.{u}) (test : ZFSet.{u} → Prop) :=
  ∃ L ∈ N, ∃ R ∈ N, IsFunc V V L ∧ IsFunc V V R ∧
    ∀ n ∈ omega, ∀ x ∈ V, ∀ y ∈ V, PlaceAt n x y ∈ Y ↔ EncodedCell V J F L R test n x y

include U in
theorem indexed_table (vm : V ∈ M) (wm : omega ∈ M) (z : ∅ ∈ V) (em : E ∈ M)
    (idx : GridIndex V J E) (h : UniversalSquare M V F) (hm : H ∈ M)
    {test : ZFSet.{u} → Prop} (k : IndexedBy (Requests V) V Y H test) :
    PackedGuest M V J F Y test := by
  have p := U.prod vm vm
  obtain ⟨T,tm,t,e⟩ := move_function U (U.prod (U.prod wm p) wm) p vm em hm idx.2.1 k.1 z
  obtain ⟨L,lm,R,rm,a,b,c⟩ := h.2.2 T tm t
  refine ⟨_,lm,_,rm,a,b,?_⟩
  intro n i x d y m
  have req : PlaceAt n x y ∈ Requests V := pair_mem_prod.mpr ⟨i,pair_mem_prod.mpr ⟨d,m⟩⟩
  rw [k.2 _ req]
  constructor
  · rintro ⟨k,l,o,f,u,r⟩
    obtain ⟨t,w,_⟩ := idx.1.1.2 _ (pair_mem_prod.mpr ⟨d,pair_mem_prod.mpr ⟨i,l⟩⟩)
    have tv := (pair_mem_prod.mp (idx.1.1.1 w)).2
    obtain ⟨p,q,_⟩ := a.2 _ tv
    obtain ⟨j,s,_⟩ := b.2 _ m
    exact ⟨k,l,t,tv,w,p,(pair_mem_prod.mp (a.1 q)).2,j,(pair_mem_prod.mp (b.1 s)).2,q,s,o,f,
      (c _ tv _ m _ _ q s o).mp ((e _ _ (idx.2.2 n i x d y m k l t w) o).mpr u),r⟩
  rintro ⟨k,l,t,tv,w,p,_,j,_,q,s,o,f,u,r⟩
  exact ⟨k,l,o,f,(e _ _ (idx.2.2 n i x d y m k l t w) o).mp ((c _ tv _ m _ _ q s o).mpr u),r⟩

end IU1634.Internal
