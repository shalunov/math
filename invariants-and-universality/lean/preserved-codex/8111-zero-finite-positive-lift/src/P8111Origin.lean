import P8111Success

/-! Read the actual finish prefix and certify it on the announced tree. -/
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


structure Origin (c : ClosedPayoff T P) (k : N M) (s z a Q w f b R : M.obj) : Prop where
  announced : Fixed.Announcement c k s (cut b (ask k)) z a Q w f
  matched : cut b (reply k) = f
  length : depth T b = finish k
  inQ : M.mem b Q
  success : Success T P Q b R

theorem prepare (d : Fixed.Shared c k s h z a Q w f) (r : Region T P Q B F X G)
    (u : M.mem h Q) (l : finish k ≤ depth T h) (m : Fixed.Matched k h a)
    (safe : Clear T k X (cut h (finish k))) :
    Ready T P k Q (cut h (finish k)) B F X G ∧
    Origin c k s z a Q w f (cut h (finish k)) (defense T k Q (cut h (finish k)) X) := by
  have v := r.tree.sub _ u
  have e : Ready T P k Q (cut h (finish k)) B F X G :=
    ⟨r,r.tree.closed _ u _ l,dcut v l,safe⟩
  refine ⟨e,?_,?_,e.length,e.stem,e.success c⟩
  · rw [(finite_node (T:=T) v).cut_cut (sub_of_le l) (le_of_lt (trans (earlier k) (later k)))]
    exact d.readback
  rw [(finite_node (T:=T) v).cut_cut (sub_of_le l) (le_of_lt (later k))]
  exact d.matched.mp m

def response (_T : Tree M) (k : N M) (b R : M.obj) := M.ordered (read M b (reply k).v) R
def medium (T : Tree M) (k : N M) (w b R : M.obj) := snoc w (reply k) (response T k b R)

theorem Origin.legal (o : Origin c k s z a Q w f b R) : M.mem b T.nodes :=
  o.announced.second.1.sub _ o.inQ

theorem Origin.pruned (o : Origin c k s z a Q w f b R) : Pruned T R := o.success.1.1

theorem Origin.raw (o : Origin c k s z a Q w f b R) :
    b = snoc f (reply k) (read M b (reply k).v) := by
  have v := finite_node (T:=T) o.legal
  rw [o.length] at v
  have e := v.split (n:=reply k) (sub_of_le (refl (finish k)))
  rw [o.matched] at e
  exact v.cut_self.symm.trans e

theorem Origin.extends_reply (o : Origin c k s z a Q w f b R)
    (u : M.mem h T.nodes) (v : Below T b h) :
    Fixed.Announcement c k s (cut h (ask k)) z a Q w f ∧ Fixed.Matched k h a ∧
    cut h (reply k) = f ∧ cut h (finish k) = b ∧
    b = snoc f (reply k) (read M h (reply k).v) ∧
    response T k b R = M.ordered (read M h (reply k).v) R := by
  have l : reply k < depth T b := by rw [o.length]; exact later _
  have d : Fixed.Announcement c k s (cut h (ask k)) z a Q w f := by
    rw [Negative.prefix_cut u v (le_of_lt (trans (earlier k) l))]
    exact o.announced
  have j := (Negative.prefix_cut u v (le_of_lt l)).trans o.matched
  refine ⟨d,(d.match_iff u (ll (le_of_lt l) v.1)).mpr j,j,by rw [← o.length]; exact v.2,?_⟩
  rw [Negative.prefix_read v l]
  exact ⟨o.raw,rfl⟩

end IU8111DC.TreeGame.Challenge.Positive
