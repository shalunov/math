import S8111Trace

/-! Internal induction on model lengths from the actual reply, independent of any external induction principle for the model. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Phase
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {B F G H L J P Q R U W X Y A D' a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


theorem Policy.along (d : Policy c k s A z a Q w f B F X G t L J) (u : Trace T f J h)
    (l : finish k ≤ n) (r : n ≤ depth T h) : Good T P k f Q X (cut h n) := by
  have first (v : finish k ≤ depth T h) : Good T P k f Q X (cut h (finish k)) := by
    have b := (d.setup.matching u.1 u.2.1).2.2
    obtain ⟨e,w⟩ := u.edge (n:=reply k) (Sle.mp v)
    rw [b] at e w
    change Good T P k f Q X (cut h (S (reply k)))
    rw [w]
    exact (d.setup.first_reply e.1).2.2.2.1
  suffices ∀ i : N M, finish k ≤ i → i ≤ depth T h → Good T P k f Q X (cut h i) from
    this n l r
  intro i
  apply D.ind (r:=fun j => finish k ≤ j → j ≤ depth T h → Good T P k f Q X (cut h j)) _ _ _ i
  · let j := Num.norm (V.root M)
    exact ((Num.const (finish k)).le j).imp ((j.le (Num.const (depth T h))).imp
      (goodD T P k f Q X (cutD (V.const h) j)))
  · intro a b
    have e := anti a (zle _)
    rw [← e]
    exact first (ll a b)
  intro i ih a b
  rcases a with a|a
  · rw [← a]
    exact first (ll (Or.inl a) b)
  obtain ⟨m,y⟩ := u.edge (Sle.mp b)
  rw [y]
  exact d.next_good (ih (ltS.mp a) (le_of_lt (Sle.mp b))) m

theorem Policy.current (d : Policy c k s A z a Q w f B F X G t L J)
    (u : Trace T f J h) (l : finish k ≤ depth T h) : Good T P k f Q X h := by
  have r := d.along u l (refl _)
  rwa [(finite_node (T:=T) u.1).cut_self] at r

theorem Policy.all_traces (d : Policy c k s A z a Q w f B F X G t L J) (u : Trace T f J h) :
    h = f ∨ Good T P k f Q X h := by
  have j := u.2.1
  rcases j.1 with e|e
  · have b := j.2
    rw [e,(finite_node (T:=T) u.1).cut_self] at b
    exact .inl b
  rw [d.setup.offer.readback.stem_length] at e
  exact .inr (d.current u (Sle.mpr e))

theorem Policy.descent (d : Policy c k s A z a Q w f B F X G t L J) (u : Trace T f J h)
    (l : finish k ≤ n) (r : n < depth T h) (v : Pending T P k Q X (cut h n)) :
    Reachability.Lower M X G (cut h n) (cut h (S n)) ∧
    (Pending T P k Q X (cut h (S n)) ∨
      (Locked T P k Q (cut h (S n)) ∧ Negative.first T P k (cut h (S n)) = S n ∧
        Negative.witness T P k (cut h (S n)) = cut h (S n))) := by
  obtain ⟨j,e⟩ := u.edge r
  have b := d.pending_step (d.along u l (le_of_lt r)) j v
  dsimp only at b
  rw [← e,dcut u.1 (le_of_lt r)] at b
  exact b

end IU8111DC.TreeGame.Challenge.Phase
