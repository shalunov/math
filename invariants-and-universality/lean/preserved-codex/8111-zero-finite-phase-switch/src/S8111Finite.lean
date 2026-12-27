import S8111Edges

/-! One internally coded rule and one internal trace set for the fixed selected announcement. -/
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


structure FiniteSwitch (c : ClosedPayoff T P) (k : N M)
    (s A z a Q w f B F X G t L J H : M.obj) : Prop where
  policy : Policy c k s A z a Q w f B F X G t L J
  domain : ∀ h, M.mem h H ↔ M.mem h T.nodes ∧ Below T f h ∧ Obeys (M:=M) True J h (depth T h).v
  stem : M.mem f H ∧ read M J (cut f (ask k)) = a ∧ read M s z = M.ordered a Q
  reply : ∀ x, OptionAt T f x →
    let h := snoc f (depth T f) x
    M.mem h H ∧ depth T h = finish k ∧ Turn True (depth T h) ∧ M.mem h Q ∧
    Invariant c k s z a Q w f X h ∧
    (M.mem f X → ¬M.mem f (missing T P) → Reachability.Lower M X G f h) ∧
    (M.mem f (missing T P) → M.mem h (missing T P)) ∧
    (M.mem h (missing T P) → Locked T P k Q h ∧ Negative.first T P k h = finish k ∧
      Negative.witness T P k h = h)
  trace : ∀ h, M.mem h H → h = f ∨ Invariant c k s z a Q w f X h
  cuts : ∀ h, M.mem h H → ∀ i : N M, finish k ≤ i → i ≤ depth T h →
    M.mem (cut h i) H ∧ Invariant c k s z a Q w f X (cut h i)
  edges : ∀ h, M.mem h H → finish k ≤ depth T h → ∀ x,
    (M.mem (snoc h (depth T h) x) H ↔ Transition T P k s Q w f X G t J h x)
  own : ∀ h, M.mem h H → finish k ≤ depth T h → Turn True (depth T h) →
    M.mem (snoc h (depth T h) (read M J h)) H ∧
    Transition T P k s Q w f X G t J h (read M J h)
  other : ∀ h, M.mem h H → finish k ≤ depth T h → Turn False (depth T h) →
    ∀ x, OptionAt T h x → M.mem (snoc h (depth T h) x) H ∧
      Transition T P k s Q w f X G t J h x
  descent : ∀ h, M.mem h H → ∀ i : N M, finish k ≤ i → i < depth T h →
    Pending T P k Q X (cut h i) → Reachability.Lower M X G (cut h i) (cut h (S i))
  early_hit : ∀ h, M.mem h H → finish k ≤ depth T h → ∀ i : N M, i ≤ finish k →
    M.mem (cut h i) (missing T P) → Locked T P k Q h ∧ Negative.first T P k h = finish k ∧
      Negative.witness T P k h = cut h (finish k)
  permanent : ∀ h, M.mem h H → Locked T P k Q h → ∀ g, M.mem g T.nodes → Below T h g →
    Locked T P k Q g ∧ Negative.first T P k g = Negative.first T P k h ∧
    Negative.witness T P k g = Negative.witness T P k h
  forced : ∀ h, M.mem h H → Locked T P k Q h → ∀ i : N M, finish k ≤ i →
    i < Negative.first T P k h →
    let b := Negative.witness T P k h
    let y := noWord T P k w h
    (∀ x, M.mem x T.alphabet → M.mem (snoc (cut h i) i x) (Negative.cert T b) →
      x = read M h i.v) ∧
    (Turn True i → raw M s (cut y i) = read M h i.v ∧ read M s (cut y i) = read M y i.v)

theorem Policy.finite (d : Policy c k s A z a Q w f B F X G t L J) :
    FiniteSwitch c k s A z a Q w f B F X G t L J (traces T f J) := by
  have mem := trace_iff T f J
  refine ⟨d,mem,⟨(mem _).mpr d.trace_stem,d.stem.2.2,d.setup.offer.readback.chosen⟩,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x e
    obtain ⟨l,r,q,g,a',j,v⟩ := d.setup.first_reply e
    have u := d.trace_reply e
    exact ⟨(mem _).mpr u,l,r,q,d.invariant u g.2.2.1,a',v,j⟩
  · intro h e
    have u := (mem h).mp e
    exact (d.all_traces u).imp_right (fun v => d.invariant u v.2.2.1)
  · intro h e i l r
    have u := (mem h).mp e
    have v := u.earlier (by rw [d.setup.offer.readback.stem_length]; exact ll (le_of_lt (later k)) l) r
    exact ⟨(mem _).mpr v,d.invariant v (by rwa [dcut u.1 r])⟩
  · intro h e l x
    exact (mem _).trans (d.edges ((mem h).mp e) l x)
  · intro h e l r
    have q := d.true_edge ((mem h).mp e) l r
    exact ⟨(mem _).mpr q.1,q.2⟩
  · intro h e l r x v
    have q := d.false_edge ((mem h).mp e) l r v
    exact ⟨(mem _).mpr q.1,q.2⟩
  · intro h e i l r v
    exact (d.descent ((mem h).mp e) l r v).1
  · intro h e l i a' v
    have u := (mem h).mp e
    obtain ⟨r,j,y⟩ := fits_finish u.1 l a' v
    exact ⟨((d.current u l).exact d.setup.region).2.2.mpr r,j,y⟩
  · intro h e r g a' v
    exact r.extends_all ((mem h).mp e).1 a' v
  intro h e r i l v
  have u := (mem h).mp e
  exact d.setup.forced u.1 u.2.1 r l v

end IU8111DC.TreeGame.Challenge.Phase
