import IU11122Serialize

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

variable {ρ m : V.obj}

def CodedAt (V : ZFCModel.{0}) (k J L a z : V.obj) :=
  ∃ e s y c r h d f U H Z l ρ u, a = stamp V e s y c r h d f U H Z ∧
    z = V.ordered u (V.ordered l ρ) ∧ Serialized V k J L s d U Z l ρ u

theorem dCodedAt (V : ZFCModel.{0}) (k J L a z : Nat) :
    V.D (fun t => CodedAt V (t k) (t J) (t L) (t a) (t z)) := by
  unfold CodedAt
  repeat' first | apply dStamp | apply dSerialized | apply D.both | apply D.some
  treeCode V

theorem unpack_coded (h0 : CodedAt V k J L a z)
    (eq : a = stamp V e s y c r h d f U H Z) :
    ∃ l ρ u, z = V.ordered u (V.ordered l ρ) ∧ Serialized V k J L s d U Z l ρ u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,l,ρ,u,e0,ez,ser⟩ := h0
  rw [eq] at e0
  simp only [stamp,tag_pair (V := V)] at e0
  obtain ⟨⟨rfl,rfl⟩,⟨⟨rfl,rfl⟩,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl,rfl⟩ := e0
  exact ⟨l,ρ,u,ez,ser⟩

def CodeMap (V : ZFCModel.{0}) (k X J L T W B C : V.obj) :=
  (∃ Y, V.Map W X Y) ∧ (∀ z, V.mem z B ↔ V.Map z V.omega V.omega) ∧ V.Map C X B ∧
    ∀ i, V.mem i X → CodedAt V k J L (V.app T i) (V.app W i) ∧
      ∃ a, V.app W i = V.ordered (V.app C i) a


variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

theorem serialize_family (fam : GroundFamily fair P p X τ Q q F M T)
    (lx : Lexicon V J A L) (full : ∀ a, IsLetter V J a → V.mem a A) :
    ∃ W B C, CodeMap V k X J L T W B C := by
  let rel : GroundRelation V := fun z i w => ∃ a, V.atPair (z 0) i a ∧
    CodedAt V (z 1) (z 2) (z 3) a w
  have dr : InternallyCodedRelation V rel := by
    intro idx i w
    unfold rel
    apply D.some
    apply D.both (D.atPair V (idx 0+1) (i+1) 0)
    apply dCodedAt
  obtain ⟨_,mt⟩ := fam.2.2.2.1
  obtain ⟨Y,W,mw,sel⟩ := collect_graph dr (push T (push k (push J (V.env L)))) (X := X) (by
    intro i hi
    obtain ⟨e,s,y,c,r,h,d,f,U,H,Z,eq,cert,_⟩ := family_member fair P fam hi
    obtain ⟨_,_,sj,_,ls,_,_,_,_,_,_,_,_,tab,pack⟩ := open_cert fair P fam.1 cert
    obtain ⟨l,ρ,u,ser⟩ := serialize fair.1 sj ls lx full tab pack
    exact ⟨_,_,(mt.2 _ hi).2,_,_,_,_,_,_,_,_,_,_,_,_,_,_,eq,rfl,ser⟩)
  have entry (i) (hi : V.mem i X) : CodedAt V k J L (V.app T i) (V.app W i) := by
    obtain ⟨a,ea,cz⟩ := sel i hi
    rw [map_at mt ea]
    exact cz
  obtain ⟨B,hB⟩ := V.map_space V.omega V.omega
  obtain ⟨R,hR⟩ := V.relate X B (V.env W) (fun z =>
    ∃ a b, V.atPair (z 2) (z 0) a ∧ a = V.ordered (z 1) b) (by int16410)
  obtain ⟨C,mc,hc⟩ := select hR (by
    intro i hi
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,u,_,eq,ser⟩ := entry i hi
    exact ⟨u,(hB _).mpr ser.2.1,_,_,(mw.2 _ hi).2,eq⟩)
  refine ⟨W,B,C,⟨_,mw⟩,hB,mc,fun i hi => ⟨entry _ hi,?_⟩⟩
  obtain ⟨a,b,ea,eq⟩ := hc i hi
  exact ⟨b,(map_at mw ea).trans eq⟩

end
end IU11122
