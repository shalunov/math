import N8111First

/-! The witness is stable on the entire original cone above it, including extensions which leave the offered quasitree. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Negative
universe u
variable {M : Model.{u}}
open Classical Fixed
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {B F G H J P Q R U W X a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


theorem prefix_cut (v : M.mem h T.nodes) (a : Below T b h) (l : n ≤ depth T b) :
    cut h n = cut b n := by
  rw [← (finite_node (T:=T) v).cut_cut (sub_of_le a.1) l,a.2]

theorem prefix_read (a : Below T b h) (l : n < depth T b) :
    read M h n.v = read M b n.v := by

  rw [← cut_get h l,a.2]

theorem ordered_cuts (v : M.mem h T.nodes) (d : n ≤ m) (l : m ≤ depth T h) :
    Below T (cut h n) (cut h m) := by
  rw [Below,dcut v (ll d l),dcut v l]
  exact ⟨d,(finite_node (T:=T) v).cut_cut (sub_of_le l) d⟩

structure Located (T : Tree M) (P : M.obj) (k m : N M) (b : M.obj) : Prop where
  legal : M.mem b T.nodes
  length : depth T b = m
  long : finish k ≤ m
  miss : M.mem b (missing T P)
  earlier : ∀ i : N M, finish k ≤ i → i < m → ¬M.mem (cut b i) (missing T P)

theorem locate (u : M.mem h T.nodes) (a : Available T P k h) :
    Located T P k (first T P k h) (witness T P k h) := by
  obtain ⟨e,j,g⟩ := witness_spec u a
  obtain ⟨l,_,_,z⟩ := (first_iff a _).mp rfl
  refine ⟨((missing_iff _ _ _).mp g).1,e,l,g,fun i x y => ?_⟩
  rw [← prefix_cut u j (by rw [e]; exact le_of_lt y)]
  exact z i x y

theorem Located.cut_eq (d : Located T P k m b) (v : Below T b h) : cut h m = b :=
  by rw [← d.length,v.2]

theorem Located.bound (d : Located T P k m b) (v : Below T b h) : m ≤ depth T h :=
  by rw [← d.length]; exact v.1

theorem Located.smallest (d : Located T P k m b) (u : M.mem h T.nodes) (v : Below T b h) :
    Machine.Smallest (Candidate T P k h) m := by
  refine ⟨⟨d.long,d.bound v,by rw [d.cut_eq v]; exact d.miss⟩,?_⟩
  intro j l t
  have eq := prefix_cut u v (n:=j) (by rw [d.length]; exact le_of_lt l)
  exact d.earlier _ t.1 l (eq ▸ t.2.2)

theorem Located.stable (d : Located T P k m b) (u : M.mem h T.nodes) (v : Below T b h) :
    first T P k h = m ∧ witness T P k h = b := by
  have p := d.smallest u v
  have a : Available T P k h := ⟨m,p.1⟩
  have e := (first_spec a).eq p
  exact ⟨e,by rw [witness,e,d.cut_eq v]⟩

end IU8111DC.TreeGame.Challenge.Negative
