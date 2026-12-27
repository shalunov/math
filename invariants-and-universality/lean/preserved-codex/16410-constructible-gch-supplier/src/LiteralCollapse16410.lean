import CondensationStage16410
import InnerReadback16410

/-! The reflected collapse is the literal level at its ordinal trace. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage

namespace Readback
variable {M : ZFCModel.{0}} {D : M.obj → Prop} {x y z f A B S T : M.obj}

open Condense
variable {t i R H F : M.obj}

def UniverseTrace (M : ZFCModel.{0}) (D : M.obj → Prop) :=
  (∀ x, D x → ∃ j, D j ∧ ∃ y, D y ∧ Cert M D j y ∧ M.mem x y) ∧
  (∀ j, D j → M.Ordinal j → ∃ y, D y ∧ Cert M D j y)

theorem trace_formula : U (fun M D _ => UniverseTrace M D) := by
  unfold UniverseTrace
  apply U.both
  · apply U.every;apply U.some;apply U.some;apply U.both;apply U.cert;apply U.mem
  apply U.every;apply U.imp;apply U.ord;apply U.some;apply U.cert

theorem trace_class (M : ZFCModel.{0}) : UniverseTrace M (InL M) := by
  constructor
  · rintro _ ⟨j,o,h⟩
    exact ⟨j,inL_ordinal o,_,inL_level o,cert_class o,h⟩
  exact fun _ _ o => ⟨_,inL_level o,cert_class o⟩

theorem trace_level (tr : M.isTrans R) (o : M.Ordinal i)
    (ord : ∀ j, M.mem j i ↔ M.mem j R ∧ M.Ordinal j)
    (lim : NoLast M i) (c : UniverseTrace M (fun x => M.mem x R)) : R=L M i := by
  apply M.laws.ext;intro x
  constructor
  · intro hx
    obtain ⟨j,m,y,_,p,q⟩ := c.1 x hx
    obtain ⟨oj,rfl⟩ := cert_read p
    exact L_subset oj o (o.1 _ ((ord _).mpr ⟨m,oj⟩)) _ q
  intro h
  obtain ⟨j,m,p⟩ := (mem_L o x).mp h
  obtain ⟨k,v,r⟩ := lim j m
  obtain ⟨e,b⟩ := (ord k).mp v
  obtain ⟨y,s,g⟩ := c.2 k e b
  rw [(cert_read g).2] at s
  exact tr _ s _ ((mem_L b x).mpr ⟨j,r,p⟩)

/-- The bounded Skolem hull and collapse of the preserved checkpoint,
now with its range identified as a literal level at the bounded height. -/
theorem literal_collapse (ht : M.InfiniteCard t) (hx : M.sub x t) (l : InL M x) :
    ∃ a H T F i, M.Ordinal a ∧ NoLast M a ∧ NoLast M i ∧
      HullImage M t x (L M a) H T F (L M i) i ∧
      ∀ j, M.mem j i ↔ ∃ b, M.mem b H ∧ M.mem b a ∧ M.ev F b=j := by
  obtain ⟨p,d⟩ := trace_formula
  obtain ⟨a,H,T,F,R,i,o,w,h,n,c,e⟩ := reflected_collapse ht hx l p
  let v : Nat → M.obj := fun _ => t
  have l' : ∀ j, InL M (v j) := fun _ => inL_ordinal ht.1.1
  have u := (truthL M v p).mp ((d M _ (universeL M) v l').mpr (trace_class M))
  have q := (e v (fun _ => h.card_mem)).mpr u
  have wr : World M (fun y => M.mem y R) := by
    refine ⟨fun a => h.transitive _ a _,?_⟩
    rcases ht.2 with rfl|m
    · exact h.card_image
    exact h.transitive _ h.card_image _ m
  have read := (d M _ wr (fun j => M.ev F (v j))
    (fun _ => ev_mem h.collapse.graph h.card_mem)).mp ((truthSet M R _ p).mpr q)
  have r := trace_level h.transitive h.height h.trace n read
  subst R
  exact ⟨a,H,T,F,i,o,w,n,h,c⟩

theorem subset_height (ht : M.InfiniteCard t) (hx : M.sub x t) (l : InL M x) :
    ∃ i, M.Ordinal i ∧ M.AtMost i t ∧ M.mem x (L M i) := by
  obtain ⟨_,_,_,_,i,_,_,_,h,_⟩ := literal_collapse ht hx l
  exact ⟨i,h.height,h.height_bound,h.subset_image⟩

theorem height_producer (M : ZFCModel.{0}) (a b k : Obj M) (z : (inner M a b k).ZFC) :
    let V : ZFCModel.{0} := ⟨inner M a b k,z⟩
    ∀ t, V.InfiniteCard t → ∀ x, V.sub x t →
      ∃ i, V.Ordinal i ∧ V.AtMost i t ∧ V.mem x (L V i) :=
  fun _ ht x hx => subset_height ht hx (inner_constructible M a b k z x)
end Readback
end IU16410.Construct
