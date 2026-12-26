import IU892DBaireCatUnion
import IU892DRegularity

/-! Lines 1417–1421. Pair twice to enumerate all budget, level and position
triples internally. At an invalid position the exceptional set is empty. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests.Avoid
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c J F A B s t U H d f i j k n m a b x y z u E l r p q : M}

open Paste

def Indexed (J A n E : M) : Prop :=
  ∃ p j k i s, PairAt J n p i ∧ PairAt J p j k ∧ ListAt A j k s ∧ Get s i E

theorem indexedD (J A n E : α) :
    D fun e : α → M => Indexed (e J) (e A) (e n) (e E) := by
  unfold Indexed
  apply D.ex; apply D.ex; apply D.ex; apply D.ex; apply D.ex
  apply D.conj; apply dPairAt; apply D.conj; apply dPairAt
  apply D.conj; apply D.ListAt; apply D.Get

theorem Indexed.unique (hJ : ListsPairs J w) (hA : BankAt A w) {E' : M}
    (h : Indexed J A n E) (h' : Indexed J A n E') : E = E' := by
  obtain ⟨p,j,k,i,s,hp,hjk,hs,he⟩ := h
  obtain ⟨p',j',k',i',s',hp',hjk',hs',he'⟩ := h'
  obtain ⟨rfl,rfl⟩ := hp.unique hp' hJ
  obtain ⟨rfl,rfl⟩ := hjk.unique hjk' hJ
  obtain ⟨_,_,_,hg⟩ := hA.2.2 j k s hs
  obtain ⟨f,hf,hfs⟩ := hs
  obtain ⟨f',hf',hfs'⟩ := hs'
  have ef := hA.1.2.2 _ _ _ hf' hf
  subst f'
  have es := (hA.2.1 _ _ hf).2.2 _ _ _ hfs' hfs
  subst s'
  exact hg.2.2 _ _ _ he he'

theorem indexed_hit (Z : ZF M) (hw : Omega w) (hJ : ListsPairs J w)
    (hA : BankAt A w) (hs : ListAt A j k s) (he : Get s i E) :
    ∃ n, n ∈ₘ w ∧ Indexed J A n E := by
  obtain ⟨d,hd,_,hg⟩ := hA.2.2 j k s hs
  obtain ⟨f,hf,hfs⟩ := id hs
  obtain ⟨p,hp⟩ := hJ.hit Z (hA.1.domain hf) ((hA.2.1 j f hf).domain hfs)
  obtain ⟨_,hr,_⟩ := id hp
  obtain ⟨n,hn⟩ := hJ.hit Z (hJ.1.domain hr) (hw.closed Z hd _ (hg.domain he))
  obtain ⟨_,ht,_⟩ := id hn
  exact ⟨n,hJ.1.domain ht,p,j,k,i,s,hn,hp,hs,he⟩

/-- This row consists only of points in the meager test section, if any,
at the indicated position. All parameters refer to the original bank. -/
def Bad (J A z t u x U c w n y : M) : Prop :=
  ∃ E b, Indexed J A n E ∧ TestSection b z t u E x U ∧ MeagerIn b c w ∧ y ∈ₘ b

theorem badD (J A z t u x U c w n y : α) :
    D fun e : α → M => Bad (e J) (e A) (e z) (e t) (e u) (e x) (e U)
      (e c) (e w) (e n) (e y) := by
  unfold Bad
  apply D.ex; apply D.ex; apply D.conj; apply indexedD; apply D.conj; apply D.TestSection
  apply D.conj; apply D.MeagerIn; apply D.atom

theorem bad_sequence (Z : ZF M) (hJ : ListsPairs J w) (hA : BankAt A w)
    (z t u x U c : M) :
    ∃ F, Graph F w ∧ (∀ n b, Get F n b → MeagerIn b c w) ∧
      ∀ n b, Get F n b → ∀ y, Bad J A z t u x U c w n y → y ∈ₘ b := by
  obtain ⟨v,hv⟩ := Z.power c
  obtain ⟨F,hF,he⟩ := Z.makeMap w v (fun e => ∀ y, y ∈ₘ e sndV ↔ y ∈ₘ e (par c) ∧
    Bad (e (par J)) (e (par A)) (e (par z)) (e (par t)) (e (par u)) (e (par x))
      (e (par U)) (e (par c)) (e (par w)) (e fstV) y)
    (by apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom; apply badD)
    (by
      intro n _
      obtain ⟨b,hb⟩ := Z.cut c (fun e => Bad (e (param J)) (e (param A)) (e (param z))
        (e (param t)) (e (param u)) (e (param x)) (e (param U)) (e (param c))
        (e (param w)) (e (param n)) (e arg)) (by apply badD)
      refine ⟨b,⟨(hv b).mpr (fun y h => ((hb y).mp h).1),hb⟩,?_⟩
      exact fun b' h => Z.ext fun y => (h.2 y).trans (hb y).symm)
  change ∀ n b, Get F n b → ∀ y, y ∈ₘ b ↔ y ∈ₘ c ∧ Bad J A z t u x U c w n y at he
  refine ⟨F,hF.1,?_,?_⟩
  · intro n b hb
    by_cases h : ∃ y, y ∈ₘ b
    · obtain ⟨y,hy⟩ := h
      obtain ⟨_,E,a,hidx,ha,hm,_⟩ := (he n b hb y).mp hy
      apply hm.down
      intro y' hy'
      obtain ⟨_,E',a',hidx',ha',_,hy'⟩ := (he n b hb y').mp hy'
      have e := hidx'.unique hJ hA hidx
      subst E'
      exact (ha y').mpr ((ha' y').mp hy')
    · obtain ⟨_,_,hv⟩ := vacant Z c w
      exact hv.down fun y hy => (h ⟨y,hy⟩).elim
  · intro n b hb y h
    obtain ⟨_,_,_,_,hm,hy⟩ := id h
    exact (he n b hb y).mpr ⟨hm.1 y hy,h⟩

theorem meager_sections (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hA : BankAt A w) (z t u x U : M) :
    ∃ m, MeagerIn m c w ∧ ∀ j k i s E b, ListAt A j k s → Get s i E →
      TestSection b z t u E x U → MeagerIn b c w → Sub b m := by
  obtain ⟨_,J,_,_,_,hj,ej,_⟩ := Pairing.enumerations Z hw
  have hJ : ListsPairs J w := ⟨hj,ej⟩
  obtain ⟨F,hF,hb,hcov⟩ := bad_sequence Z hJ hA z t u x U c
  obtain ⟨m,hm,hsub⟩ := meager_bound_seq Z hw ad hc hF hb
  refine ⟨m,hm,fun j k i s E b hs he ht hme => ?_⟩
  obtain ⟨n,hn,hi⟩ := indexed_hit Z hw hJ hA hs he
  obtain ⟨a,ha⟩ := hF.2.1 n hn
  exact fun y hy => hsub n a ha y (hcov n a ha y ⟨E,b,hi,ht,hme,hy⟩)

#check meager_sections
#print axioms indexedD
#print axioms Indexed.unique
#print axioms indexed_hit
#print axioms badD
#print axioms bad_sequence
#print axioms meager_sections
end IU.SmallTests.Avoid
