import H8111Canonical

/-! The two internal maps restrict to an isomorphism on the levels through the challenge round. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {A B X Y Z U R Q H f g h p s x y z : M.obj} {n m k l : N M}


def slice (T : Tree M) (n : N M) :=
  Chart.part M T.nodes (fun f => depth T f ≤ n)

theorem slice_iff (T : Tree M) (n : N M) (f : M.obj) :
    M.mem f (slice T n) ↔ M.mem f T.nodes ∧ depth T f ≤ n :=
  Chart.part_spec ((depthD T (V.root M)).le (Num.const _)) f

theorem slice_cut (v : M.mem f (slice T n)) (e : m ≤ depth T f) :
    M.mem (cut f m) (slice T n) := by
  obtain ⟨a,l⟩ := (slice_iff _ _ _).mp v
  exact (slice_iff _ _ _).mpr ⟨T.closed _ a _ e,by rw [dcut a e]; exact ll e l⟩

def inverseGraph (T : Tree M) (k : N M) := draw M (slice T (ask k)) (canonical T)

theorem inverse_exact (T : Tree M) (k : N M) :
    Exact M (slice T (ask k)) (canonical T) (inverseGraph T k) :=
  draw_spec _ (canonicalD T (V.root M))

theorem inverse_read (v : M.mem f (slice T (ask k))) :
    read M (inverseGraph T k) f = canonical T f := (inverse_exact T k).get v

structure Fixes (L T : Tree M) (n : N M) (P J : M.obj) : Prop where
  forward : Projection L T P
  restricted : Maps M (slice L n) (slice T n) (clip M (slice L n) P)
  backward : Maps M (slice T n) (slice L n) J
  left : ∀ f, M.mem f (slice T n) → read M P (read M J f) = f
  right : ∀ z, M.mem z (slice L n) → read M J (read M P z) = z
  length : ∀ f, M.mem f (slice T n) → depth L (read M J f) = depth T f
  initial : ∀ f, M.mem f (slice T n) → ∀ m, m ≤ depth T f →
    cut (read M J f) m = read M J (cut f m)

theorem slice_projection {L : Tree M} (e : Projection L T X)
    (v : M.mem z (slice L n)) : M.mem (read M X z) (slice T n) := by
  obtain ⟨a,w⟩ := (slice_iff _ _ _).mp v
  exact (slice_iff _ _ _).mpr ⟨e.maps.2 _ a,by rw [e.length _ a]; exact w⟩

theorem fixing (c : ClosedPayoff T U) (k : N M) :
    Fixes (arena c k) T (ask k) (projectionGraph T U k) (inverseGraph T k) := by
  have p := projection c k
  refine ⟨p,?_,?_,?_,?_,?_,?_⟩
  · exact (draw_spec _ ((V.const (projectionGraph T U k)).rd (V.root M))).maps
      (fun _ a => slice_projection p a)
  · apply (inverse_exact T k).maps
    intro f a
    obtain ⟨v,l⟩ := (slice_iff _ _ _).mp a
    have d : depth (arena c k) (canonical T f) = depth T f := (canonical_map v).length
    exact (slice_iff _ _ _).mpr ⟨(canonical_run U v l).node,by rw [d]; exact l⟩
  · intro f h
    rw [inverse_read h]
    obtain ⟨v,l⟩ := (slice_iff _ _ _).mp h
    exact left_inverse v l _
  · intro z h
    rw [inverse_read (slice_projection p h)]
    obtain ⟨v,l⟩ := (slice_iff _ _ _).mp h
    exact right_inverse ((arena_iff c k _).mp v) l
  · intro f h
    rw [inverse_read h]
    exact (canonical_map ((slice_iff _ _ _).mp h).1).length
  intro f h n l
  rw [inverse_read h,inverse_read (slice_cut h l)]
  exact canonical_cut ((slice_iff _ _ _).mp h).1 l

theorem parity_fixed (c : ClosedPayoff T U) (k : N M) (r : Prop) :
    (∀ f, M.mem f (slice T (ask k)) →
       (Turn r (depth (arena c k) (read M (inverseGraph T k) f)) ↔ Turn r (depth T f))) ∧
    (∀ z, M.mem z (arena c k).nodes →
       (Turn r (depth T (read M (projectionGraph T U k) z)) ↔ Turn r (depth (arena c k) z))) :=
  ⟨fun _ h => by rw [(fixing c k).length _ h],fun _ h => by rw [(projection c k).length _ h]⟩

theorem prefix_fixed (c : ClosedPayoff T U) (v : M.mem f (slice T (ask k)))
    (w : M.mem g (slice T (ask k))) :
    Below (arena c k) (read M (inverseGraph T k) f) (read M (inverseGraph T k) g) ↔
      Below T f g := by
  have j := fixing c k
  rw [Below,j.length _ v,j.length _ w,Below]
  apply and_congr_right; intro l
  rw [j.initial _ w _ l]
  exact ⟨fun a => by rw [← j.left _ (slice_cut w l),a,j.left _ v],fun h => by rw [h]⟩

end IU8111DC.TreeGame.Challenge
