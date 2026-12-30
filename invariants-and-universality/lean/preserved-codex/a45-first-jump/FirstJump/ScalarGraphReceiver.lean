import FirstJump.Scalar.Internal
import FirstJump.CodingReceiver

/-! The closed scalar graph used in the model's recovery argument.
We retain both binary names at ties. Randomness is needed on the
reference side for the strict order and at the target for uniqueness. -/

open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal.Cubical (rank_agree)
open FirstJump.Scalar.Internal (Graph evenTape oddTape Cell graphD evenD oddD pair_agreement
  separation_forward earlier_separated random_nondyadic earlier_of_rank
  random_preimage recover_pair transform transform_graph unique_image)

noncomputable section
namespace FirstJump.ScalarGraphReceiver
universe u
variable {M : Model.{u}}

def rel (r z m : Real M) := Graph (evenTape r) (oddTape r) z m

theorem in_model (M : Model.{u}) : AttainmentInternal.InModel (rel (M:=M)) :=
  fun r z m => graphD (evenD r) (oddD r) z m

theorem transfer {r r' z z' m m' : Real M} {n : N M}
    (hr : Agree r r' (ev n)) (hz : Agree z z' n) (hm : Agree m m' n) :
    Cell (evenTape r) (oddTape r) z m n ↔ Cell (evenTape r') (oddTape r') z' m' n := by
  obtain ⟨a,b⟩ := pair_agreement hr
  simp only [Cell,rank_agree a,rank_agree b,rank_agree hz,rank_agree hm]

theorem compact (M : Model.{u}) : AttainmentInternal.Compact (rel (M:=M)) := by
  intro r z m h n
  obtain ⟨r',z',m',g,a,b,c⟩ := h (ev n)
  exact (transfer a (b.mono (leP _ _)) (c.mono (leP _ _))).mpr (g n)

theorem order (o r : Real M) (_ : TLe r o) (a b c e : Real M)
    (p : MartinLof o b) (h : AttainmentInternal.Earlier a b)
    (u : rel r a c) (v : rel r b e) : AttainmentInternal.Earlier c e := by
  obtain ⟨n,l⟩ := separation_forward u v (earlier_separated h (.inr (random_nondyadic p)))
  exact earlier_of_rank (IU823FO.trans (next _) l)

theorem pre (o r : Real M) (t : TLe r o) (m : Real M) (p : MartinLof o m) :
    ∃ w, MartinLof o w ∧ rel r w m := by
  have a : TLe (join (evenTape r) (oddTape r)) o := by rwa [recover_pair]
  obtain ⟨w,g,v⟩ := random_preimage ((join_l _ _).trans a) ((join_r _ _).trans a) p
  exact ⟨w,v,g⟩

theorem unique (o r : Real M) (_ : TLe r o) (z m : Real M)
    (p : MartinLof o m) (h : rel r z m) : transform r z = m :=
  unique_image (random_nondyadic p) h (transform_graph r z)

end FirstJump.ScalarGraphReceiver
