import S8111Entry

/-! Direct commitment at the first missing prefix in Q, even when the present node has left Q. -/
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
variable {T : Tree M} {B F G H J P Q R U W X Y A D' a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


theorem first_new (v : M.mem h T.nodes) (u : OptionAt T h x)
    (l : finish k ≤ depth T h) (no : ¬Negative.Available T P k h)
    (hit : M.mem (snoc h (depth T h) x) (missing T P)) :
    let g := snoc h (depth T h) x
    Negative.Available T P k g ∧ Negative.first T P k g = S (depth T h) ∧
    Negative.witness T P k g = g := by
  let g := snoc h (depth T h) x
  have e : depth T g = S (depth T h) := next_length v u.1
  have a := (hit_iff u.2 (ll l (child v u.1).1)).mpr hit
  have j : cut g (S (depth T h)) = g := ((finite_node (T:=T) v).snoc_map u.1).cut_self
  have r : Negative.first T P k g = S (depth T h) := by
    apply (Negative.first_iff a _).mpr
    refine ⟨ll l (le_of_lt (next _)),by rw [e]; exact refl _,by rw [j]; exact hit,?_⟩
    intro i p q m
    have b := ltS.mp q
    exact no ⟨i,p,b,(Negative.prefix_cut u.2 (child v u.1) b) ▸ m⟩
  exact ⟨a,r,by change Negative.witness T P k g = g; rw [Negative.witness,r,j]⟩

theorem Locked.extends_all (o : Locked T P k Q h) (v : M.mem h T.nodes)
    (u : M.mem g T.nodes) (l : Below T h g) :
    Locked T P k Q g ∧ Negative.first T P k g = Negative.first T P k h ∧
    Negative.witness T P k g = Negative.witness T P k h := by
  have found := Negative.locate v o.1
  have p := (Negative.witness_spec v o.1).2.1.transitive l u
  have e := found.stable u p
  exact ⟨⟨⟨_,(found.smallest u p).1⟩,by rw [e.2]; exact o.2⟩,e⟩

theorem Setup.committed (d : Setup c k s A z a Q w f B F X G t)
    (u : M.mem h T.nodes) (v : Below T f h) (o : Locked T P k Q h) :
    let m := Negative.first T P k h
    let b := Negative.witness T P k h
    Negative.Origin c k s z a Q w f m b ∧
    M.mem b X ∧ Below T f b ∧ M.mem h (Negative.cone T b) ∧
    Negative.Family c k s z a Q w f m b (Negative.indices T P k b) (Negative.lifts T k w b) := by
  have found := Negative.locate u o.1
  have l := (Negative.witness_spec u o.1).2.1
  have p := common v l u (by rw [d.offer.readback.stem_length,found.length]; exact ll (le_of_lt (later k)) found.long)
  obtain ⟨j,_,q⟩ := d.matching found.legal p
  have g : Negative.Origin c k s z a Q w f (Negative.first T P k h) (Negative.witness T P k h) :=
    ⟨found,j.readback,q,o.2⟩
  exact ⟨g,d.region.hit o.2 found.miss,p,(Negative.mem_cone _ _ _).mpr ⟨u,l⟩,g.family⟩

theorem Setup.witness_exact (d : Setup c k s A z a Q w f B F X G t)
    (u : M.mem h T.nodes) (v : Below T f h) (o : Locked T P k Q h) :
    let m := Negative.first T P k h
    let b := Negative.witness T P k h
    Machine.Smallest (Negative.Candidate T P k h) m ∧
    cut h m = b ∧ M.mem b Q ∧ M.mem b X ∧ cut b (reply k) = f ∧
    (∀ i : N M, finish k ≤ i → i ≤ depth T h →
      (M.mem (cut h i) (missing T P) ↔ m ≤ i)) := by
  obtain ⟨r,x,_⟩ := d.committed u v o
  refine ⟨Negative.first_spec o.1,rfl,o.2,x,r.matched,fun i a l => ⟨?_,?_⟩⟩
  · intro y
    exact Negative.least_le ⟨a,l,y⟩
  intro j
  exact persist (T.closed _ u _ l) (Negative.ordered_cuts u j l) r.found.miss

end IU8111DC.TreeGame.Challenge.Phase
