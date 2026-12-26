import IU892MCategory
import IU892DScripts
import IU892DPairAppend

/-! A set which depends on n bits is relatively clopen and Borel.
The proof uses internal induction, gluing the two children at each
node. It applies also to an internally finite, nonstandard level. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {b c w a n m u v : M}

def Pieces (a c b w n : M) : Prop :=
  ∀ s, MapTo s n b → ∃ d, BorelSet d c w ∧ ∀ x, x ∈ₘ d ↔ x ∈ₘ a ∧ Sub s x

theorem piecesD {α : Type*} (a c b w n : α) :
    D fun e : α → M => Pieces (e a) (e c) (e b) (e w) (e n) := by
  unfold Pieces
  apply D.all; apply D.imp; apply D.MapTo; apply D.ex; apply D.conj; apply D.BorelSet
  apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom; apply D.sub

theorem pieces_step (Z : ZF M) (hb : Binary b) (hc : PowerOf c w b)
    (ha : Sub a c) (hn : n ∈ₘ w) (hm : Succ m n) (h : Pieces a c b w m) :
    Pieces a c b w n := by
  intro s hs
  obtain ⟨z,o,hz,ho,hbo⟩ := hb
  have hz' := One.single (o := o) ⟨z,hz,ho⟩ hz Z
  have child (k : M) (hk : k ∈ₘ b) :
      ∃ d, BorelSet d c w ∧ ∀ x, x ∈ₘ d ↔ (x ∈ₘ a ∧ Sub s x) ∧ Get x n k := by
    obtain ⟨t,ht⟩ := Pairing.extend Z s n k
    obtain ⟨d,hd,he⟩ := h t (Pairing.extend_map Z hs hk hm ht)
    refine ⟨d,hd,fun x => (he x).trans ?_⟩
    constructor
    · rintro ⟨hxa,htx⟩
      obtain ⟨p,hp⟩ := Z.op n k
      exact ⟨⟨hxa,fun q hq => htx q ((ht q).mpr (.inl hq))⟩,
        p,hp,htx p ((ht p).mpr (.inr hp))⟩
    · rintro ⟨⟨hxa,hsx⟩,hx⟩
      exact ⟨hxa,fun q hq => ((ht q).mp hq).elim (hsx q) (fun h' => (h'.read Z x).mp hx)⟩
  obtain ⟨u,hu,hzu⟩ := child z ((hbo z).mpr (.inl ((hz' z).mpr rfl)))
  obtain ⟨v,hv,hov⟩ := child o ((hbo o).mpr (.inr rfl))
  obtain ⟨d,hd⟩ := Z.join u v
  refine ⟨d,BorelSet.join hd hu hv,fun x => ?_⟩
  rw [hd x,hzu x,hov x]
  constructor
  · exact fun h => h.elim And.left And.left
  · intro h
    have hx := (hc x).mp (ha x h.1)
    obtain ⟨k,hk⟩ := hx.total hn
    rcases (hbo k).mp (hx.range hk) with he | he
    · exact .inl ⟨h,(hz' k).mp he ▸ hk⟩
    · exact .inr ⟨h,he ▸ hk⟩

theorem pieces_borel (Z : ZF M) (hw : Omega w) (hb : Binary b) (hc : PowerOf c w b)
    (ha : Sub a c) (hn : n ∈ₘ w) (h : Pieces a c b w n) : BorelSet a c w := by
  refine hw.induct Z (fun e => Pieces (e (param a)) (e (param c)) (e (param b))
    (e (param w)) (e arg) → BorelSet (e (param a)) (e (param c)) (e (param w)))
    (by apply D.imp; apply piecesD; apply D.BorelSet) ?_ ?_ n hn h
  · intro z hz h
    obtain ⟨d,hd,he⟩ := h z (hz.map b)
    change ∀ x, x ∈ₘ d ↔ x ∈ₘ a ∧ Sub z x at he
    have eq : d = a := Z.ext fun x => (he x).trans
      ⟨And.left,fun hx => ⟨hx,fun t ht => (hz t ht).elim⟩⟩
    subst d
    exact hd
  · exact fun _ _ hi hj ih h => ih (pieces_step Z hb hc ha hi hj h)

/-- Membership is constant on each of the level-n cylinders. -/
def Level (a c b n : M) : Prop := Sub a c ∧ ∀ s, MapTo s n b →
  ∀ x y, x ∈ₘ a → y ∈ₘ c → Sub s x → Sub s y → y ∈ₘ a

theorem Level.diff (h : Level a c b n) (hu : DiffSet u c a) : Level u c b n := by
  refine ⟨fun y hy => ((hu y).mp hy).1,fun s hs x y hx hy hsx hsy => ?_⟩
  obtain ⟨hxc,hxa⟩ := (hu x).mp hx
  exact (hu y).mpr ⟨hy,fun hya => hxa (h.2 s hs y x hya hxc hsy hsx)⟩

theorem Level.openIn (Z : ZF M) (hw : Omega w) (hb : Binary b) (hc : PowerOf c w b)
    (hn : n ∈ₘ w) (h : Level a c b n) : OpenIn a c w := by
  refine ⟨h.1,fun x hx => ?_⟩
  obtain ⟨s,hs,hsx⟩ := BM.restrict_script Z ((hc x).mp (h.1 x hx)) (hw.closed Z hn)
  exact ⟨s,⟨b,n,hb,hn,hs⟩,hsx,fun y hy hsy => h.2 s hs x y hx hy hsx hsy⟩

theorem Level.borel (Z : ZF M) (hw : Omega w) (hb : Binary b) (hc : PowerOf c w b)
    (hn : n ∈ₘ w) (h : Level a c b n) : BorelSet a c w := by
  apply pieces_borel Z hw hb hc h.1 hn
  intro s hs
  obtain ⟨u,hu⟩ := Z.cut a (fun e => Sub (e (param s)) (e arg)) (by apply D.sub)
  change ∀ x, x ∈ₘ u ↔ x ∈ₘ a ∧ Sub s x at hu
  refine ⟨u,⟨fun x hx => h.1 x ((hu x).mp hx).1,?_⟩,hu⟩
  intro r hr
  by_cases he : ∃ x, x ∈ₘ u
  · obtain ⟨x,hx⟩ := he
    obtain ⟨hxa,hsx⟩ := (hu x).mp hx
    refine hr.2 u s ⟨b,n,hb,hn,hs⟩ (fun y => (hu y).trans ?_)
    exact ⟨fun q => ⟨h.1 y q.1,q.2⟩,fun q => ⟨h.2 s hs x y hxa q.1 hsx q.2,q.2⟩⟩
  · exact hr.1.2.2.1 c u hr.1.2.1 (fun y => iff_of_false (fun hy => he ⟨y,hy⟩)
      (fun q => q.2 q.1))

def Clopen (a c w : M) : Prop :=
  OpenIn a c w ∧ ∃ d, DiffSet d c a ∧ OpenIn d c w

theorem Level.clopen (Z : ZF M) (hw : Omega w) (hb : Binary b) (hc : PowerOf c w b)
    (hn : n ∈ₘ w) (h : Level a c b n) : Clopen a c w := by
  obtain ⟨d,hd⟩ := Z.diff c a
  exact ⟨h.openIn Z hw hb hc hn,d,hd,(h.diff hd).openIn Z hw hb hc hn⟩

#check Level.borel
#check Level.clopen
#print axioms piecesD
#print axioms pieces_step
#print axioms pieces_borel
#print axioms Level.diff
#print axioms Level.openIn
#print axioms Level.borel
#print axioms Level.clopen
end DMeasure
end IU.SmallTests
