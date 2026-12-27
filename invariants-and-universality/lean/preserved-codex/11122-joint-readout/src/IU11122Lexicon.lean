import IU11122CountableAlphabet

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

def IsLetter (V : ZFCModel.{0}) (J a : V.obj) :=
  ∃ m u t, a = V.ordered m (V.ordered u t) ∧ Letter V J m u t

theorem dIsLetter (V : ZFCModel.{0}) (J a : Nat) :
    V.D (fun z => IsLetter V (z J) (z a)) := by
  unfold IsLetter Letter
  apply D.some; apply D.some; apply D.some
  apply D.both
  · treeCode V
  apply D.both
  · treeCode V
  apply D.both
  · apply D.neg; treeCode V; exact 0
  apply D.both (dFin V 1 (J+1+1+1))
  apply D.every; apply D.imp (D.atom V 0 1)
  apply D.some; apply D.some
  apply D.both (D.atom V 1 5)
  apply D.both
  · apply liftgraph <;> first | apply tIndex | apply tTwo
  · treeCode V

theorem make_book (Jω : V.Product V.omega V.omega J) :
    ∃ A, Book V J A ∧ ∀ a, IsLetter V J a → V.mem a A := by
  have cJ := V.omega_square Jω
  have ct : V.AtMost V.two V.omega :=
    sub_bound (M := V) (V.omega_ord.1 _ (V.laws.infinity.1.2 _ (1 : N V).num))
  obtain ⟨U,cu,hU⟩ := finite_alphabet cJ
  obtain ⟨P,hP⟩ := V.cartesian J V.two
  obtain ⟨B,cb,hB⟩ := finite_alphabet (pair_count hP cJ ct)
  have co := V.refl_bound V.omega
  obtain ⟨R,hR⟩ := V.cartesian V.omega B
  obtain ⟨T,ct,hT⟩ := finite_alphabet (pair_count hR co cb)
  obtain ⟨Y,hY⟩ := V.cartesian U T
  obtain ⟨X,hX⟩ := V.cartesian V.omega Y
  have cx := pair_count hX co (pair_count hY cu ct)
  obtain ⟨A,hA⟩ := V.cut X (V.env J) (fun z => IsLetter V (z 1) (z 0)) (dIsLetter V 1 0)
  have sub : V.sub A X := fun a h => ((hA _).mp h).1
  refine ⟨A,⟨Jω,ZFCModel.trans (sub_bound sub) cx,fun a h => ((hA _).mp h).2⟩,?_⟩
  intro a ha
  apply (hA _).mpr
  refine ⟨?_,ha⟩
  obtain ⟨m,u,t,rfl,h⟩ := ha
  have fin := h.2.2.1
  refine (hX _).mpr ⟨_,_,h.1,(hY _).mpr ⟨_,_,(hU _).mpr fin,
    (hT _).mpr ⟨?_,letter_finite h⟩,rfl⟩,rfl⟩
  intro v hv
  obtain ⟨i,z,mi,mz,rfl⟩ := h.2.2.2 v hv
  refine (hR _).mpr ⟨_,_,V.omega_ord.1 _ h.1 _ mi,(hB _).mpr
    ⟨?_,finite_graph fin.2 mz⟩,rfl⟩
  intro w mw
  obtain ⟨k,mk,e⟩ := mz.1 _ mw
  exact (hP w).mpr ⟨k,_,fin.1 _ mk,(mz.2 _ mk).1,e⟩

/-- A shared alphabet for Baire names. A natural which repeats another
letter has exactly the same decoding. There are no unallocated digits. -/
def Lexicon (V : ZFCModel.{0}) (J A L : V.obj) :=
  Book V J A ∧ V.Map L V.omega A ∧ V.Onto L V.omega A

theorem full_lexicon (V : ZFCModel.{0}) :
    ∃ J A L, Lexicon V J A L ∧ ∀ a, IsLetter V J a → V.mem a A := by
  obtain ⟨J,jp⟩ := V.cartesian V.omega V.omega
  obtain ⟨A,book,full⟩ := make_book jp
  have ne : ∃ a, V.mem a A := ⟨_,full _ ⟨V.one,V.empty,V.empty,rfl,(1 : N V).num,
    one_ne V.laws,finite_zero V J,fun _ m => (V.laws.empty_spec _ m).elim⟩⟩
  obtain ⟨L,ml,on'⟩ := onto_of_small book.2.1 ne
  exact ⟨J,A,L,⟨book,ml,on'⟩,full⟩

theorem decode_unique {m m' u' t' : V.obj}
    (ml : V.Map L V.omega A) (ec : V.Map e V.omega V.omega)
    (l : V.atPair e n x) (l' : V.atPair e n y)
    (h : V.atPair L x (V.ordered m (V.ordered u t)))
    (h' : V.atPair L y (V.ordered m' (V.ordered u' t'))) :
    m = m' ∧ u = u' ∧ t = t' := by
  have eq := (map_at ec l).symm.trans (map_at ec l')
  subst y
  obtain ⟨em,z⟩ := ordered_inj (M := V) ((map_at ml h).symm.trans (map_at ml h'))
  exact ⟨em,ordered_inj (M := V) z⟩

end
end IU11122
