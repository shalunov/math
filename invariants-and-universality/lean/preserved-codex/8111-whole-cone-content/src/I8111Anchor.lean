import I8111Decide

/-! Fixing expressed from the source, without having to select an inverse. Stable under both composition and lowering the fixed level. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T D A₀ : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


def Anchored (d : Cover D T) (n : N M) :=
  (∀ h, M.mem h T.nodes → depth T h ≤ n →
    ∃ z, M.mem z D.nodes ∧ read M d.node z = h ∧
      ∀ y, M.mem y D.nodes → read M d.node y = h → y = z) ∧
  ∀ r (m : N M), m ≤ n → ∀ s, Legal D r m.v s → ∀ z, M.mem z (turns D r m.v) →
    read M d.node (snoc z (depth D z) (read M s z)) =
      snoc (read M d.node z) (depth D z) (read M (send (d.table r) m s) (read M d.node z))

theorem projected_turn {r : Prop} (d : Projection D T G) (v : M.mem z (turns D r X)) :
    M.mem (read M G z) (turns T r X) := by
  obtain ⟨u,t,l⟩ := (turns_iff _ _ _ _).mp v
  rw [turns_iff,d.length _ u]
  exact ⟨d.maps.2 _ u,t,l⟩

theorem Fixing.anchor {d : Cover D T} (a : Fixing d n J) : Anchored d n := by
  constructor
  · intro h u l
    have t := (slice_iff _ _ _).mpr ⟨u,l⟩
    refine ⟨_,((slice_iff _ _ _).mp (a.nodes.backward.2 _ t)).1,a.nodes.left _ t,?_⟩
    intro y v e
    rw [← e]
    exact (a.nodes.right _ ((slice_iff _ _ _).mpr ⟨v,by rw [← d.projection.length _ v,e]; exact l⟩)).symm
  intro r m l s v z t
  obtain ⟨u,_,h⟩ := (turns_iff _ _ _ _).mp t
  have j := a.levels r m l s v _ (projected_turn d.projection t)
  have b : M.mem z (slice D n) := (slice_iff _ _ _).mpr ⟨u,le_of_lt (tll h l)⟩
  dsimp only at j
  rwa [a.nodes.right _ b,d.projection.length _ u] at j

theorem Anchored.mono {d : Cover D T} (a : Anchored d n) (l : m ≤ n) : Anchored d m :=
  ⟨fun h u j => a.1 h u (ll j l),fun r i j => a.2 r i (ll j l)⟩

theorem anchor_id (T : Tree M) (n : N M) : Anchored (identity T) n := by
  constructor
  · intro h u _
    exact ⟨h,u,unity_get u,fun _ v e => (unity_get v).symm.trans e⟩
  intro r m _ s v z t
  have u := ((turns_iff _ _ _ _).mp t).1
  have e : (identity T).table r = identityLevels T r := id_table T r
  rw [e,identity_send v,identity_node u,identity_node (v.2 _ t)]

theorem Anchored.comp {d : Cover D T} {a : Cover T A₀} (e : Anchored d n)
    (b : Anchored a n) : Anchored (d.comp a) n := by
  constructor
  · intro h u l
    obtain ⟨g,v,f,m⟩ := b.1 _ u l
    obtain ⟨z,w,j,q⟩ := e.1 _ v (by rw [← a.projection.length _ v,f]; exact l)
    refine ⟨z,w,by rw [Cover.comp_node _ _ w,j,f],?_⟩
    intro y t o
    rw [Cover.comp_node _ _ t] at o
    exact q y t (m _ (d.projection.maps.2 _ t) o)
  intro r m l s v z t
  have u := ((turns_iff _ _ _ _).mp t).1
  have p := b.2 r m l _ ((d.levels r).legal v) _ (projected_turn d.projection t)
  have j : (d.comp a).table r = compositeLevels D r (d.table r) (a.table r) := comp_table d a r
  rw [d.projection.length _ u] at p
  rw [j,composite_send _ _ v,Cover.comp_node _ _ u,Cover.comp_node _ _ (v.2 _ t),e.2 r m l s v z t]
  exact p

end IU8111DC.TreeGame.Challenge
