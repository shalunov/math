import SharpCrossPrefixAtom
import SharpGroundAssignmentPush
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

structure SharpTruthFrame (V : ZFCModel.{0}) (U Par : V.obj) where
  C : V.obj
  E : V.obj
  D : V.obj
  Rank : V.obj
  EL : V.obj
  ER : V.obj
  ML : V.obj
  MR : V.obj
  Mk : V.obj
  Fl : V.obj
  Fr : V.obj
  Bdy : V.obj
  A : V.obj
  L : V.obj
  R : V.obj
  Q : V.obj
  H : V.obj
  S : V.obj
  nodes : V.Product C E D
  env : ∀ a, V.mem a E → V.Map a V.omega U
  closure : ∀ a x, V.mem a E → V.mem x U → ∃ b, V.mem b E ∧ sharpAssignmentPush V a b x
  ranking : V.Map Rank D V.omega
  children : sharpChildren V D Rank L R H
  atomic : ∀ p, V.mem p A ↔ V.mem p D ∧
    ∃ c a, p = V.ordered c a ∧ sharpAtomic V EL ER ML MR Mk Par c a
  quant : ∀ p, V.mem p Q ↔ V.mem p D ∧ ∃ c a u, p = V.ordered c a ∧ V.atPair Bdy c u
  left : V.Rel D D L (fun p q => ∃ c d a, p = V.ordered c a ∧ q = V.ordered d a ∧ V.atPair Fl c d)
  right : V.Rel D D R (fun p q => ∃ c d a, p = V.ordered c a ∧ q = V.ordered d a ∧ V.atPair Fr c d)
  body : ∀ p q, V.mem p D → V.mem q D →
      (V.atPair H p q ↔ ∃ c d a b x, p = V.ordered c a ∧ q = V.ordered d b ∧
        V.atPair Bdy c d ∧ V.mem x U ∧ sharpAssignmentPush V a b x)
  truth : ∀ p, V.mem p S ↔ V.mem p D ∧ sharpTruthStep V A L R Q H S p

def sharpCodeChildMatch (V : ZFCModel.{0}) (R C C' X X' : V.obj) : Prop :=
  (∀ c d x, V.atPair R c d → V.atPair X c x →
    ∃ y, V.mem y C' ∧ V.atPair X' d y ∧ V.atPair R x y) ∧
  (∀ c d y, V.atPair R c d → V.atPair X' d y →
    ∃ x, V.mem x C ∧ V.atPair X c x ∧ V.atPair R x y)

structure SharpFrameMatch (V : ZFCModel.{0}) {U Par : V.obj}
    (G J : SharpTruthFrame V U Par) (R n : V.obj) : Prop where
  normEn : V.mem n V.omega
  eqL : ∀ c d, V.atPair R c d → ∀ i, V.atPair G.EL c i ↔ V.atPair J.EL d i
  eqR : ∀ c d, V.atPair R c d → ∀ i, V.atPair G.ER c i ↔ V.atPair J.ER d i
  memL : ∀ c d, V.atPair R c d → ∀ i, V.atPair G.ML c i ↔ V.atPair J.ML d i
  memR : ∀ c d, V.atPair R c d → ∀ i, V.atPair G.MR c i ↔ V.atPair J.MR d i
  mark : ∀ c d, V.atPair R c d → ∀ i, V.atPair G.Mk c i ↔ V.atPair J.Mk d i
  bound : ∀ c d, V.atPair R c d → sharpAtomBound V G.EL G.ER G.ML G.MR G.Mk c n
  impL : sharpCodeChildMatch V R G.C J.C G.Fl J.Fl
  impR : sharpCodeChildMatch V R G.C J.C G.Fr J.Fr
  allBody : sharpCodeChildMatch V R G.C J.C G.Bdy J.Bdy

theorem sharp_paired_frame_truth {U Par R n : V.obj}
    (G J : SharpTruthFrame V U Par) (h : SharpFrameMatch V G J R n)
    {c d a b : V.obj} (gc : V.mem c G.C) (jd : V.mem d J.C)
    (ga : V.mem a G.E) (jb : V.mem b J.E)
    (cd : V.atPair R c d) (equal : sharpAssignmentAgree V n a b) :
    V.mem (V.ordered c a) G.S ↔ V.mem (V.ordered d b) J.S := by
  obtain ⟨B,br⟩ := sharp_cross_prefix_relation V G.D J.D R n
  have dom (p q : V.obj) (b : V.atPair B p q) := sharp_rel_bound_cross br b
  have atomMatch (p q : V.obj) (b : V.atPair B p q) : V.mem p G.A ↔ V.mem q J.A := by
    obtain ⟨hp,hq⟩ := dom p q b
    obtain ⟨c,d,a,b,pa,qb,k,e⟩ := (br.2 p q hp hq).mp b
    have iff : sharpAtomic V G.EL G.ER G.ML G.MR G.Mk Par c a ↔
        sharpAtomic V J.EL J.ER J.ML J.MR J.Mk Par d b :=
      sharp_cross_prefix_atom (h.eqL _ _ k) (h.eqR _ _ k) (h.memL _ _ k)
        (h.memR _ _ k) (h.mark _ _ k) (h.bound _ _ k) e
    rw [G.atomic,J.atomic]
    constructor
    · rintro ⟨_,c',a',eq,valuation⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (pa.symm.trans eq)
      exact ⟨hq,d,b,qb,iff.mp valuation⟩
    · rintro ⟨_,d',b',eq,valuation⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (qb.symm.trans eq)
      exact ⟨hp,c,a,pa,iff.mpr valuation⟩
  have qu (p q : V.obj) (b : V.atPair B p q) : V.mem p G.Q ↔ V.mem q J.Q := by
    obtain ⟨hp,hq⟩ := dom p q b
    obtain ⟨c,d,a,b,pa,qb,k,_⟩ := (br.2 p q hp hq).mp b
    rw [G.quant,J.quant]
    constructor
    · rintro ⟨_,c',a',x,eq,edge⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (pa.symm.trans eq)
      obtain ⟨y,_,ey,_⟩ := h.allBody.1 _ _ _ k edge
      exact ⟨hq,d,b,y,qb,ey⟩
    · rintro ⟨_,d',b',y,eq,edge⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (qb.symm.trans eq)
      obtain ⟨x,_,ex,_⟩ := h.allBody.2 _ _ _ k edge
      exact ⟨hp,c,a,x,pa,ex⟩
  have left := sharp_cross_binary_match G.nodes J.nodes br G.left J.left h.impL.1 h.impL.2
  have right := sharp_cross_binary_match G.nodes J.nodes br G.right J.right h.impR.1 h.impR.2
  have body := sharp_cross_quantifier_match G.nodes J.nodes br h.normEn G.env J.env
    G.closure J.closure (fun _ _ hp e => (G.children _ _ hp (.inr (.inr e))).1)
    (fun _ _ hp e => (J.children _ _ hp (.inr (.inr e))).1) G.body J.body h.allBody.1 h.allBody.2
  exact sharp_cross_truth_bisim G.ranking G.children G.truth J.truth dom atomMatch qu left right body _ _
    ((br.2 _ _ ((G.nodes _).mpr ⟨c,a,gc,ga,rfl⟩) ((J.nodes _).mpr ⟨d,b,jd,jb,rfl⟩)).mpr
      ⟨c,d,a,b,rfl,rfl,cd,equal⟩)

end IU13B2.Dyadic.InternalTree.Loom
