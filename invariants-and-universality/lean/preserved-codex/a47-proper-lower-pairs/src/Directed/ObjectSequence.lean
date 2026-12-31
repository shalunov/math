import Directed.WidthSchedule
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

def ObjFamily (M : Model.{u}) (Z : N M → M.obj → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {p : Γ → N M} {v : Γ → M.obj}, Num A p → IU823FO.V A v →
    D A (fun a => Z (p a) (v a))

def terms (M : Model.{u}) (G : M.obj) (i : N M) := IU823FO.read M G i.v

theorem termsD (g : IU823FO.V A v) (i : Num A p) :
    IU823FO.V A (fun z => terms M (v z) (p z)) := g.rd i.v

/-- Countable choice of arbitrary model objects from a fixed set,
using the same indexed nodes as the book's internal DC argument. -/
theorem select_objects (dc : DC M) {Z : N M → M.obj → Prop}
    (d : ObjFamily M Z) (h : ∀ i, ∃ g, M.mem g K ∧ Z i g) :
    ∃ G, ∀ i, M.mem (terms M G i) K ∧ Z i (terms M G i) := by
  let T₀ := M.sUnion (M.pair M.omega K)
  let nodes := fun z => ∃ i : N M, ∃ g, z = M.ordered i.v g ∧ M.mem g K ∧ Z i g
  have u : D (base M) nodes := by
    apply D.exN
    apply D.ex
    let i := (Num.norm (V.last (base M))).up
    let g := V.last (base M).up
    exact ((V.root M).up.up.eq (i.v.ord g)).and ((g.mem (V.const K)).and (d i g))
  obtain ⟨X,e⟩ := sep (M.power (M.power T₀)) u
  have z (i : N M) : ∃ g, M.mem (M.ordered i.v g) X := by
    obtain ⟨g,a,b⟩ := h i
    refine ⟨g,(e _).mpr ⟨pair_bound ?_ ?_,i,g,rfl,a,b⟩⟩
    · exact (M.union_spec _ _).mpr ⟨M.omega,(M.pair_spec _ _ _).mpr (.inl rfl),i.ok⟩
    exact (M.union_spec _ _).mpr ⟨K,(M.pair_spec _ _ _).mpr (.inr rfl),a⟩
  obtain ⟨R,v⟩ := sep (M.power (M.power X)) (p:=IU8111.Steps M) (by unfold IU8111.Steps; fd)
  have totalR : ∀ a, M.mem a X → ∃ y, M.mem y X ∧ M.atPair R a y := by
    intro a ha
    obtain ⟨i,g,rfl,_⟩ := ((e a).mp ha).2
    obtain ⟨l,hl⟩ := z (S i)
    exact ⟨_,hl,(v _).mpr ⟨pair_bound ha hl,i,g,l,rfl⟩⟩
  obtain ⟨g,hg⟩ := z 0
  obtain ⟨G,hG,h0,r⟩ := dc X R totalR _ hg
  have numbered (i : N M) : ∃ b, terms M G i = M.ordered i.v b := by
    apply D.ind (r:=fun j => ∃ b, terms M G j = M.ordered j.v b) _ ⟨_,h0⟩ _ i
    · unfold terms; fd
    rintro j ⟨l,hl⟩
    obtain ⟨t,f,a,w⟩ := ((v _).mp (r j)).2
    obtain ⟨w1,w2⟩ := op_inj (M:=M) w
    have eq := N.ext (op_inj (M:=M) (hl.symm.trans w1)).1
    exact ⟨a,by rw [← eq] at w2; exact w2⟩
  let forget := fun i : N M => pick M.empty (fun b => terms M G i = M.ordered i.v b)
  have f : IU823FO.V (base M) (fun z => forget (asN M z)) := by
    apply V.pick (r:=fun y b => terms M G (asN M y) = M.ordered (asN M y).v b) (V.const _)
    unfold terms; fd
  obtain ⟨H,vh⟩ := seq_exists M (f:=forget) f
  refine ⟨H,fun i => ?_⟩
  obtain ⟨b,hb⟩ := numbered i
  obtain ⟨j,c,hc,t⟩ := ((e _).mp (hG.2 i)).2
  obtain ⟨e1,e2⟩ := op_inj (M:=M) (hb.symm.trans hc)
  have readB : forget i = b := pick_spec (p:=fun y => terms M G i = M.ordered i.v y) hb
    (fun _ a => (op_inj (M:=M) (a.symm.trans hb)).2)
  rw [terms,vh,readB,e2,N.ext e1]
  exact t

end Observation

end Directed
