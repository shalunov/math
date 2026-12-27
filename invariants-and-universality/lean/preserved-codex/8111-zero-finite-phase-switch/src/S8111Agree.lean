import S8111Forced

/-! Finite compatibility of the actual marked lift from the announcement onward. The pending interval has no assigned lift. -/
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


def AgreesFromAsk (M : Model.{u}) (k : N M) (s y : M.obj) (m : N M) :=
  ∀ i : N M, ask k ≤ i → i < m → Turn True i → read M y i.v = read M s (cut y i)

theorem from_finish (v : cut y (ask k) = z) (u : read M y (ask k).v = read M s z)
    (q : ∀ i : N M, finish k ≤ i → i < m → Turn True i → read M s (cut y i) = read M y i.v) :
    AgreesFromAsk M k s y m := by
  intro i l b r
  rcases l with e|e
  · rw [← e,v,u]
  have j : reply k ≤ i := Sle.mpr e
  rcases j with j|j
  · rw [← j] at r
    exact ((other_turn _).mp (reply_turn k) r).elim
  exact (q i (Sle.mpr j) b r).symm

theorem label_eq (v : Strategy (arena c k) True s) (node : M.mem h T.nodes)
    (r : Run T P k (depth T h) y) (p : read M (projectionGraph T P k) y = h)
    (ans : carried T y (finish k) = R)
    (l : finish k ≤ n) (e : n < depth T h) (turn : Turn True n)
    (q : read M h n.v = raw M s (cut y n))
    (t : read M y n.v = M.ordered (read M h n.v) (residual T R (cut h (S n)))) :
    read M s (cut y n) = read M y n.v := by
  obtain ⟨u,pl,a⟩ := at_cut r p l (le_of_lt e) ans
  obtain ⟨_,_,_,lab,_⟩ := selected_step v u l turn a
  rw [pl,← q,← (finite_node (T:=T) node).split (sub_of_le (Sle.mpr e))] at lab
  exact lab.trans t.symm

theorem Policy.positive_agree (d : Policy c k s A z a Q w f B F X G t L J)
    (u : Trace T f J h) (l : finish k ≤ depth T h) (e : Safe T k Q X h) :
    AgreesFromAsk M k s (yesWord T k Q X w h) (depth T h) := by
  have p := (d.setup.yes u.2.1 l e).2.2.2
  apply from_finish p.ask_node p.chosen
  intro i j m r
  have g := d.along u j (le_of_lt m)
  obtain ⟨a,q⟩ := d.setup.safe_prefix g.2.1 g.2.2.1 (initial u.1 (le_of_lt m)) e
  have b := dcut u.1 (le_of_lt m)
  rw [b] at q
  apply label_eq d.setup.strategy u.1 p.run p.projects p.fixed j m r _ (p.tail _ j m)
  rw [q,u.2.2 i m r,d.safe g (by rwa [b]) a]

theorem Setup.after_witness (d : Setup c k s A z a Q w f B F X G t)
    (v : M.mem h T.nodes) (j : Below T f h) (o : Locked T P k Q h)
    (l : Negative.first T P k h ≤ n) (e : n ≤ depth T h) :
    Locked T P k Q (cut h n) ∧
    Negative.first T P k (cut h n) = Negative.first T P k h ∧
    Negative.witness T P k (cut h n) = Negative.witness T P k h ∧
    cut (noWord T P k w h) n = noWord T P k w (cut h n) := by
  have r := (d.committed v j o).1
  have a := T.closed _ v _ e
  have g := initial v e
  have b := Negative.ordered_cuts v l e
  have m := r.found.stable a b
  refine ⟨⟨⟨_,(r.found.smallest a b).1⟩,by rw [m.2]; exact o.2⟩,m.1,m.2,?_⟩
  have p := r.truncate a b g v
  rw [dcut v e] at p
  unfold noWord
  rw [m.2]
  exact p

theorem Policy.negative_agree (d : Policy c k s A z a Q w f B F X G t L J)
    (u : Trace T f J h) (o : Locked T P k Q h) :
    AgreesFromAsk M k s (noWord T P k w h) (depth T h) := by
  have p := (d.setup.no u.1 u.2.1 o).2.2.2
  apply from_finish p.ask_node p.chosen
  intro i j m r
  rcases split_lt i (Negative.first T P k h) with l|l
  · exact ((d.setup.forced u.1 u.2.1 o j l).2 r).2
  have g := d.along u j (le_of_lt m)
  obtain ⟨a,_,_,q⟩ := d.setup.after_witness u.1 u.2.1 o l (le_of_lt m)
  apply label_eq d.setup.strategy u.1 p.run p.projects p.fixed j m r _ (p.tail _ j m)
  rw [q,u.2.2 i m r,d.locked g (by rwa [dcut u.1 (le_of_lt m)]) a]

end IU8111DC.TreeGame.Challenge.Phase
