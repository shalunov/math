import IU13BTraceUniform
import StemBits

namespace IU13B1.TraceName
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (childBound)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2500000


open IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode

/-- Name for a subset of omega listed by an arbitrary internal
digit-by-condition table. No requirement that all rows be met. -/
theorem digits (U : M.obj) :
    ∃ y, ∀ {G}, ∀ g : Generic P G, ∀ x, g.mem x (g.name y) ↔
      ∃ i, M.mem i M.omega ∧ check L g i = x ∧ ∃ p ∈ G, M.atPair U i p := by
  obtain ⟨T,l,h⟩ := family (x := M.omega) (fun i _ => labels_total M L.carrier i)
  obtain ⟨Y,k⟩ := M.relate (M.sUnion (M.sUnion T)) L.carrier
    (push M.omega (push T (M.env U)))
    (fun s => ∃ i, M.mem i (s 2) ∧ M.atPair (s 3) i (s 0) ∧ M.atPair (s 4) i (s 1))
    (by int16410)
  change M.Rel _ _ Y (fun x p => ∃ i, M.mem i M.omega ∧ M.atPair T i x ∧ M.atPair U i p) at k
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

theorem tape (b : M.obj) (m : M.Map b M.omega A) :
    ∃ t, ∀ {G}, ∀ g : Generic P G, ∀ x, g.mem x (g.name t) ↔
      ∃ i, M.mem i M.omega ∧ M.app b i ∈ G ∧ check L g i = x := by
  obtain ⟨t,d⟩ := digits L b
  refine ⟨t,?_⟩
  intro G g x
  rw [d g x]
  constructor
  · rintro ⟨i,h,e,p,f,k⟩
    exact ⟨i,h,by rwa [map_at m k],e⟩
  rintro ⟨i,h,v,e⟩
  exact ⟨i,h,e,_,v,(m.2 _ h).2⟩

theorem bit_table (π v b : M.obj) (m : M.Map b M.omega A) :
    ∃ y, ∀ {G}, ∀ g : Generic P G, ∀ x, g.mem x (g.name y) ↔
      ∃ i, M.mem i M.omega ∧ check L g i = x ∧
        ∃ j, M.mem j M.omega ∧ M.app b j ∈ G ∧ Bit M π v i j := by
  obtain ⟨U,k⟩ := M.relate M.omega L.carrier
    (push M.omega (push b (push π (M.env v))))
    (fun s => ∃ j, M.mem j (s 2) ∧ M.atPair (s 3) j (s 1) ∧ Bit M (s 4) (s 5) (s 0) j)
    (by unfold Bit Address; int16410)
  change M.Rel _ _ U (fun i p => ∃ j, M.mem j M.omega ∧ M.atPair b j p ∧ Bit M π v i j) at k
  obtain ⟨y,d⟩ := digits L U
  refine ⟨y,?_⟩
  intro G g x
  rw [d g x]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨p,h,u⟩
    obtain ⟨j,hj,z,q⟩ := (k.2 _ _ hi ((L.valid _).mpr (g.valid _ h))).mp u
    exact ⟨_,hj,by rwa [map_at m z],q⟩
  rintro ⟨j,hj,w,q⟩
  exact ⟨_,w,(k.2 _ _ hi ((L.valid _).mpr (g.valid _ w))).mpr ⟨_,hj,(m.2 _ hj).2,q⟩⟩

end IU13B1.TraceName
