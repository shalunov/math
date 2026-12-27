import N8111Witness

/-! Pass from the supplied FixedOffer and explicit next-letter match to the exact announced prefix at the selected witness. -/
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


structure Origin (c : ClosedPayoff T P) (k : N M) (s z a Q w f : M.obj)
    (m : N M) (b : M.obj) : Prop where
  found : Located T P k m b
  announced : Announcement c k s (cut b (ask k)) z a Q w f
  matched : cut b (reply k) = f
  inQ : M.mem b Q

theorem begin_at (o : FixedOffer c k s h z a Q w f B F X G t W)
    (match_h : Fixed.Matched k h a) (v : M.mem h W) (av : Available T P k h) :
    M.mem (witness T P k h) W ∧ Below T (witness T P k h) h ∧
      Origin c k s z a Q w f (first T P k h) (witness T P k h) := by
  have u := o.guarded.pruned.sub _ v
  have d := locate u av
  have j := (witness_spec u av).2.1
  have b := o.guarded.pruned.closed _ v _ (first_spec av).1.2.1
  have l : reply k ≤ depth T (witness T P k h) := by
    rw [d.length]; exact ll (le_of_lt (later k)) d.long
  refine ⟨b,j,d,?_,?_,o.guarded.sub _ b⟩
  · rw [← prefix_cut u j (ll (le_of_lt (earlier k)) l)]
    exact o.shared.readback
  rw [← prefix_cut u j l]
  exact o.shared.matched.mp match_h

def cert (T : Tree M) (b : M.obj) := residual T T.nodes b

def response (T : Tree M) (k : N M) (b : M.obj) :=
  M.ordered (read M b (reply k).v) (cert T b)

def medium (T : Tree M) (k : N M) (w b : M.obj) := snoc w (reply k) (response T k b)

theorem Origin.long (o : Origin c k s z a Q w f m b) : finish k ≤ depth T b := by
  rw [o.found.length]; exact o.found.long

theorem Origin.medium_raw (o : Origin c k s z a Q w f m b) :
    cut b (finish k) = snoc f (reply k) (read M b (reply k).v) := by
  have e := (finite_node (T:=T) o.found.legal).split (n:=reply k) (sub_of_le o.long)
  rw [o.matched] at e
  exact e

theorem Origin.failure (o : Origin c k s z a Q w f m b) :
    Failure T P Q (cut b (finish k)) (cert T b) :=
  ⟨b,o.inQ,initial o.found.legal o.long,((missing_iff _ _ _).mp o.found.miss).2,rfl⟩

theorem Origin.on_extension (o : Origin c k s z a Q w f m b)
    (u : M.mem h T.nodes) (v : Below T b h) :
    Announcement c k s (cut h (ask k)) z a Q w f ∧ Fixed.Matched k h a ∧ cut h (reply k) = f ∧
    cut h (finish k) = snoc f (reply k) (read M h (reply k).v) ∧
    Failure T P Q (cut h (finish k)) (cert T b) ∧
    response T k b = M.ordered (read M h (reply k).v) (cert T b) := by
  have l := ll (le_of_lt (later k)) o.long
  have j := prefix_cut u v l
  have d : Announcement c k s (cut h (ask k)) z a Q w f := by
    rw [prefix_cut u v (ll (le_of_lt (earlier k)) l)]
    exact o.announced
  have r := j.trans o.matched
  refine ⟨d,(d.match_iff u (ll l v.1)).mpr r,r,?_⟩
  rw [prefix_cut u v o.long,prefix_read v (tll (later k) o.long)]
  exact ⟨o.medium_raw,o.failure,rfl⟩

end IU8111DC.TreeGame.Challenge.Negative
