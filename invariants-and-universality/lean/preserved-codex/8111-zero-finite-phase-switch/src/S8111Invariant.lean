import S8111Agree

/-! Each finite compatible prefix has an exact phase test and a mark only when safe or already committed. -/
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


structure Invariant (c : ClosedPayoff T P) (k : N M) (s z a Q w f X h : M.obj) : Prop where
  good : Good T P k f Q X h
  stem : cut h (reply k) = f
  matched : Fixed.Matched k h a
  safe_iff : Safe T k Q X h ↔ ¬Negative.Available T P k h ∧ Positive.Clear T k X h
  pending_iff : Pending T P k Q X h ↔ ¬Negative.Available T P k h ∧ ¬Positive.Clear T k X h
  locked_iff : Locked T P k Q h ↔ M.mem h (missing T P)
  safe : Safe T k Q X h →
    let b := cut h (finish k)
    let R := Positive.defense T k Q b X
    let y := yesWord T k Q X w h
    Success T P Q b R ∧ Positive.Lifted c k s z a Q w f b R h y ∧
    read M (projectionGraph T P k) y = h ∧ M.mem (cut y (finish k)) (positive T P k) ∧
    AgreesFromAsk M k s y (depth T h)
  pending : Pending T P k Q X h →
    M.mem h Q ∧ M.mem h X ∧ ¬M.mem h (missing T P) ∧
    (∃ i : N M, reply k ≤ i ∧ i ≤ depth T h ∧ M.mem (cut h i) X)
  locked : Locked T P k Q h →
    let m := Negative.first T P k h
    let b := Negative.witness T P k h
    let y := noWord T P k w h
    Negative.Origin c k s z a Q w f m b ∧
    Negative.Family c k s z a Q w f m b (Negative.indices T P k b) (Negative.lifts T k w b) ∧
    M.mem b Q ∧ M.mem b X ∧ cut b (reply k) = f ∧
    Negative.Lifted c k s z a Q w f m b h y ∧ read M (projectionGraph T P k) y = h ∧
    M.mem (cut y (finish k)) (negative T P k) ∧ AgreesFromAsk M k s y (depth T h) ∧
    (∀ i : N M, finish k ≤ i → i ≤ depth T h → (Locked T P k Q (cut h i) ↔ m ≤ i)) ∧
    (∀ i : N M, m ≤ i → i ≤ depth T h →
      Negative.witness T P k (cut h i) = b ∧ cut y i = noWord T P k w (cut h i))

theorem Policy.invariant (d : Policy c k s A z a Q w f B F X G t L J)
    (u : Trace T f J h) (l : finish k ≤ depth T h) : Invariant c k s z a Q w f X h := by
  have g := d.current u l
  obtain ⟨_,a',r⟩ := d.setup.matching u.1 u.2.1
  obtain ⟨p,q,b⟩ := g.exact d.setup.region
  refine ⟨g,r,a',p,q,b.trans (hit_iff u.1 l),?_,?_,?_⟩
  · intro v
    have y' := (d.setup.yes u.2.1 l v).2.2.2
    exact ⟨y'.success,y',y'.projects,y'.mark,d.positive_agree u l v⟩
  · intro v
    exact ⟨v.1,v.2.1,mt (hit_iff u.1 l).mpr v.2.2,_,ll (le_of_lt (later k)) l,refl _,
      by rw [(finite_node (T:=T) u.1).cut_self]; exact v.2.1⟩
  intro v
  obtain ⟨o,m,_,_,family⟩ := d.setup.committed u.1 u.2.1 v
  have y' := (d.setup.no u.1 u.2.1 v).2.2.2
  have e := (d.setup.witness_exact u.1 u.2.1 v).2.2.2.2.2
  refine ⟨o,family,v.2,m,o.matched,y',y'.projects,y'.branch,d.negative_agree u v,?_,?_⟩
  · intro i j t'
    have h' := d.along u j t'
    exact ((h'.exact d.setup.region).2.2.trans (hit_iff h'.1 h'.2.2.1)).trans (e _ j t')
  intro i j t'
  exact (d.setup.after_witness u.1 u.2.1 v j t').2.2

end IU8111DC.TreeGame.Challenge.Phase
