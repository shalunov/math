import SharpMarkedNewDefClosed
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U A : V.obj}

def sharpFrameDirect (G : SharpTruthFrame V U A) (S c a : V.obj) : Prop :=
  sharpAtomic V G.EL G.ER G.ML G.MR G.Mk A c a ∨
    (∃ d e, V.mem d G.C ∧ V.mem e G.C ∧ V.atPair G.Fl c d ∧ V.atPair G.Fr c e ∧
      (V.mem (V.ordered d a) S → V.mem (V.ordered e a) S)) ∨
    ((∃ d, V.mem d G.C ∧ V.atPair G.Bdy c d) ∧
      ∀ d b x, V.mem d G.C → V.mem b G.E → V.mem x U → V.atPair G.Bdy c d →
        sharpAssignmentPush V a b x → V.mem (V.ordered d b) S)

theorem sharp_frame_direct_equation (G : SharpTruthFrame V U A) (root : SharpFrameRootSyntax G)
    {S c a : V.obj} (cc : V.mem c G.C) (ae : V.mem a G.E) :
    sharpTruthStep V G.A G.L G.R G.Q G.H S (V.ordered c a) ↔ sharpFrameDirect G S c a := by
  let n := V.ordered c a
  have nd : V.mem n G.D := (G.nodes _).mpr ⟨c,a,cc,ae,rfl⟩
  have ato : V.mem n G.A ↔ sharpAtomic V G.EL G.ER G.ML G.MR G.Mk A c a := by
    constructor
    · intro h
      obtain ⟨_,d,b,e,h⟩ := (G.atomic n).mp h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
      exact h
    · intro h
      exact (G.atomic _).mpr ⟨nd,c,a,rfl,h⟩
  have imp : (∃ l r, V.atPair G.L n l ∧ V.atPair G.R n r ∧ (V.mem l S → V.mem r S)) ↔
      ∃ d e, V.mem d G.C ∧ V.mem e G.C ∧ V.atPair G.Fl c d ∧ V.atPair G.Fr c e ∧
          (V.mem (V.ordered d a) S → V.mem (V.ordered e a) S) := by
    constructor
    · rintro ⟨l,r,nl,nr,k⟩
      have ld := (sharp_rel_bound_cross G.left nl).2
      have rd := (sharp_rel_bound_cross G.right nr).2
      obtain ⟨c',d,b,eq,pair,fl⟩ := (G.left.2 _ _ nd ld).mp nl
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      obtain ⟨c'',e,b',eq,pair',fr⟩ := (G.right.2 _ _ nd rd).mp nr
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact ⟨d,e,(sharp_rel_bound_cross root.fl fl).2,(sharp_rel_bound_cross root.fr fr).2,
        fl,fr,fun hv => pair' ▸ k (pair.symm ▸ hv)⟩
    · rintro ⟨d,e,dc,ec,fl,fr,k⟩
      have ld := (G.nodes _).mpr ⟨d,a,dc,ae,rfl⟩
      have rd := (G.nodes _).mpr ⟨e,a,ec,ae,rfl⟩
      exact ⟨_,_,(G.left.2 _ _ nd ld).mpr ⟨c,d,a,rfl,rfl,fl⟩,
        (G.right.2 _ _ nd rd).mpr ⟨c,e,a,rfl,rfl,fr⟩,k⟩
  have qu : V.mem n G.Q ↔ ∃ d, V.mem d G.C ∧ V.atPair G.Bdy c d := by
    constructor
    · intro h
      obtain ⟨_,c',b,d,eq,tag⟩ := (G.quant n).mp h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact ⟨d,(sharp_rel_bound_cross root.bdy tag).2,tag⟩
    · rintro ⟨d,_,tag⟩
      exact (G.quant _).mpr ⟨nd,c,a,d,rfl,tag⟩
  have body : (∀ j, V.atPair G.H n j → V.mem j S) ↔
      ∀ d b x, V.mem d G.C → V.mem b G.E → V.mem x U → V.atPair G.Bdy c d →
        sharpAssignmentPush V a b x → V.mem (V.ordered d b) S := by
    constructor
    · intro h d b x dc be xu tag push
      have bd := (G.nodes _).mpr ⟨d,b,dc,be,rfl⟩
      exact h _ ((G.body _ _ nd bd).mpr ⟨c,d,a,b,x,rfl,rfl,tag,xu,push⟩)
    · intro h j row
      have jd := (G.children _ _ nd (.inr (.inr row))).1
      obtain ⟨c',d,a',b,x,eq,pair,tag,xu,push⟩ := (G.body _ _ nd jd).mp row
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      obtain ⟨d',b',dc,be,e⟩ := (G.nodes _).mp jd
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (pair.symm.trans e)
      exact pair.symm ▸ h d b x dc be xu tag push
  exact or_congr ato (or_congr imp (and_congr qu body))

theorem sharp_frame_direct_unique (G : SharpTruthFrame V U A) (root : SharpFrameRootSyntax G)
    {S : V.obj} (sub : V.sub S G.D)
    (step : ∀ c a, V.mem c G.C → V.mem a G.E →
      (V.mem (V.ordered c a) S ↔ sharpFrameDirect G S c a)) : S = G.S := by
  have sTruth (p : V.obj) : V.mem p S ↔ V.mem p G.D ∧ sharpTruthStep V G.A G.L G.R G.Q G.H S p := by
    by_cases pd : V.mem p G.D
    · obtain ⟨c,a,cc,ae,rfl⟩ := (G.nodes p).mp pd
      exact (step c a cc ae).trans ((sharp_frame_direct_equation G root cc ae).symm.trans
        ⟨fun h => ⟨pd,h⟩,And.right⟩)
    · exact ⟨fun h => (pd (sub _ h)).elim,fun h => (pd h.1).elim⟩
  exact sharp_tarski_unique G.ranking G.children sTruth G.truth

end IU13B2.Dyadic.InternalTree.Loom
