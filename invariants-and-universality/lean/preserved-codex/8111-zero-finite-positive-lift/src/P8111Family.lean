import P8111Domain

/-! A single internal graph on every safe extension of the same reply, with both truncation laws. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Positive
universe u
variable {M : Model.{u}}
open Classical Reachability
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {B F G H J P Q R U W X a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


structure Family (c : ClosedPayoff T P) (k : N M) (s z a Q w f b X R J : M.obj) : Prop where
  exact_set : R = defense T k Q b X
  origin : Origin c k s z a Q w f b R
  answer : Answered c k s z Q w b R
  branch : ∀ p, Body T R p → Body T Q p ∧ cut p (finish k) = b ∧ M.mem p P
  graph : Exact M (domain T b R) (word T k w b R) J
  map : Maps M (domain T b R) (arena c k).nodes J
  allowed : ∀ h, M.mem h (domain T b R) ↔ M.mem h Q ∧ Below T b h ∧ Clear T k X h
  starts : M.mem b (domain T b R) ∧ read M J b = medium T k w b R
  lookup : ∀ h, M.mem h (domain T b R) → Lifted c k s z a Q w f b R h (read M J h)
  coherent : ∀ g h, M.mem g (domain T b R) → M.mem h (domain T b R) → Below T g h →
    cut (read M J h) (depth T g) = read M J g
  prefixes : ∀ h, M.mem h (domain T b R) → ∀ i : N M, finish k ≤ i → i ≤ depth T h →
    M.mem (cut h i) (domain T b R) ∧ cut (read M J h) i = read M J (cut h i)
  ordered : ∀ h, M.mem h (domain T b R) → ∀ i j : N M, finish k ≤ i → i ≤ j → j ≤ depth T h →
    cut (read M J (cut h j)) i = read M J (cut h i)

theorem Ready.family (r : Ready T P k Q b B F X G)
    (o : Origin c k s z a Q w f b (defense T k Q b X)) :
    Family c k s z a Q w f b X (defense T k Q b X) (lifts T k w b (defense T k Q b X)) := by
  have d := lifts_exact T k w b (defense T k Q b X)
  have v := (mem_domain _ _ _ _).mpr ⟨r.has_stem,same o.legal⟩
  refine ⟨rfl,o,o.answered,fun _ u => r.body c u,d,d.maps ?_,safe_iff _ _ _ _ _,⟨v,?_⟩,
    fun _ u => o.lookup u,fun _ _ u t l => (o.lookup u).truncate (o.lookup t) l,?_,
    fun _ u _ _ j l e => o.two_cuts u j l e⟩
  · intro h e
    obtain ⟨u,l⟩ := (mem_domain _ _ _ _).mp e
    exact (o.run u l).node
  · have e := o.lookup v
    have g := e.run.1
    rw [o.length] at g
    exact g.cut_self.symm.trans e.middle
  intro h u i j l
  have e := o.cut_in u j l
  have t := o.pruned.sub _ ((mem_domain _ _ _ _).mp u).1
  have q := (o.lookup e).truncate (o.lookup u) (initial t l)
  rw [dcut t l] at q
  exact ⟨e,q⟩

theorem Family.shared_reply (d : Family c k s z a Q w f b X R J)
    (v : M.mem h (domain T b R)) (u : M.mem g Q) (l : finish k ≤ depth T g)
    (e : read M g (reply k).v = read M h (reply k).v) (j : cut g (reply k) = f) :
    cut g (finish k) = b ∧ (M.mem g (domain T b R) ↔ Clear T k X g) ∧
    (Clear T k X g → cut (read M J g) (finish k) = cut (read M J h) (finish k)) := by
  have a := d.origin.announced.second.1.sub _ u
  have r := (finite_node (T:=T) a).split (n:=reply k) (sub_of_le l)
  rw [e,j,← (d.lookup _ v).raw] at r
  have t : Below T b g := by rw [Below,d.origin.length]; exact ⟨l,r⟩
  have iff' := (d.allowed g).trans
    (show (M.mem g Q ∧ Below T b g ∧ Clear T k X g) ↔ Clear T k X g from
      ⟨fun m => m.2.2,fun m => ⟨u,t,m⟩⟩)
  exact ⟨r,iff',fun m => (d.lookup _ (iff'.mpr m)).middle.trans (d.lookup _ v).middle.symm⟩

end IU8111DC.TreeGame.Challenge.Positive
