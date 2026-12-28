import IU13BTraceCondition
import IU13BRunOriginal

namespace IU13B1.TraceName
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (childBound)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2500000

open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Reading
open IU13B2.Dyadic.InternalTree.Rise IU13B2.Dyadic.InternalTree.Construction
open IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge.Projective.Short
variable {π τ Z Q : M.obj} {φ ψ : Formula}

open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Rank
open IU13B2.Dyadic.FirstTrace IU13B2.Dyadic.StemCode IU13B2.Dyadic.Fragment
variable {J L₀ R₀ P₀ : M.obj}

theorem marked (X U : M.obj) :
    ∃ y, ∀ {G}, ∀ g : Generic P G, ∀ x, g.mem x (g.name y) ↔
      ∃ i, M.mem i X ∧ check L g i = x ∧ ∃ p ∈ G, M.atPair U i p := by
  obtain ⟨T,l,h⟩ := family (x := X) (fun i _ => labels_total M L.carrier i)
  obtain ⟨Y,k⟩ := M.relate (M.sUnion (M.sUnion T)) L.carrier
    (push X (push T (M.env U)))
    (fun s => ∃ i, M.mem i (s 2) ∧ M.atPair (s 3) i (s 0) ∧ M.atPair (s 4) i (s 1))
    (by int16410)
  change M.Rel _ _ Y (fun x p => ∃ i, M.mem i X ∧ M.atPair T i x ∧ M.atPair U i p) at k
  refine ⟨Y,?_⟩
  intro G g x
  rw [g.members]
  constructor
  · rintro ⟨v,p,m,e,rfl⟩
    obtain ⟨a,b,m₁,m₂,u⟩ := k.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) u
    obtain ⟨i,hi,t,d⟩ := (k.2 _ _ m₁ m₂).mp e
    exact ⟨i,hi,check_eq L g ⟨T,l,t⟩,p,m,d⟩
  rintro ⟨i,hi,rfl,p,m,d⟩
  obtain ⟨v,t⟩ := h _ hi
  exact ⟨v,p,m,(k.2 _ _ (second_bound t) ((L.valid _).mpr (g.valid _ m))).mpr ⟨i,hi,t,d⟩,
    (check_eq L g ⟨T,l,t⟩).symm⟩


def Mark (M : ZFCModel.{0}) (Q R r l : M.obj) :=
  M.mem r R ∧ ∃ v b d, M.atPair r M.empty v ∧ interpret M Q v = M.ordered b d ∧ M.mem l b

theorem marks (Q R X Y : M.obj) :
    ∃ U, M.Rel X Y U (fun i r => Mark M Q R r i) := by
  obtain ⟨T,t,m⟩ := ground_transitive_cover M R
  obtain ⟨F,f,w⟩ := Read.evaluate t Q
  have seen {r v} (a : M.mem r R) (b : M.atPair r M.empty v) :
      M.atPair f v (interpret M Q v) := by
    have l := t _ (t _ m _ a) _ b
    have i := t _ l (M.pair M.empty v) ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
    have j := t _ i v ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
    rw [interpret,←(interprets M Q v).choose_spec T F f w j]
    exact (w.map.2 _ j).2
  obtain ⟨U,h⟩ := M.relate X Y (push M.empty (push f (M.env R)))
    (fun s => M.mem (s 1) (s 4) ∧ ∃ v b d, M.atPair (s 1) (s 2) v ∧
      (∃ y, M.atPair (s 3) v y ∧ y = M.ordered b d) ∧ M.mem (s 0) b) (by int16410)
  refine ⟨U,h.1,?_⟩
  intro i p hi hp
  apply (h.2 _ _ hi hp).trans
  constructor
  · rintro ⟨r,v,b,d,j,⟨_,k,rfl⟩,n⟩
    exact ⟨r,v,b,d,j,(map_at w.map (seen r j)).symm.trans (map_at w.map k),n⟩
  rintro ⟨r,v,b,d,j,l,n⟩
  exact ⟨r,v,b,d,j,⟨_,seen r j,l⟩,n⟩

end IU13B1.TraceName
