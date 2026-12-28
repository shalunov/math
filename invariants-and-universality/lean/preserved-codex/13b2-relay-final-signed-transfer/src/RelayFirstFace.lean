import RelayFaceReveals
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

theorem first_face [Countable V.obj] (s : Cross.Stage V P L T D₀ Q R a)
    (m : Mounted s N₀ Y₀ U₀ S₀) (g : Generic (internalOrder s.it.orderOn) G)
    (W : Stock (s.world g)) {P' L' T' D' Q' R' N' Y' U' S' : (s.world g).obj}
    (s' : Cross.Stage (s.world g) P' L' T' D' Q' R' (s.world g).empty)
    (m' : Mounted s' N' Y' U' S') :
    let K := s.world g
    let e := checkInclusion s.site (s.before g)
    let Z := imageFilter e (segment V G R)
    let I := rootPull K Q' R' (s.active g W)
    ∃ X, ∃ w : Residual V R a (segment V G Q) e X,
      let o := w.orderOn (cut_order s.it.orderOn s.right)
      let o' := cut_order s'.it.orderOn s'.right
      let B := Cross.graph o
      let B' := Cross.graph o'
      ∃ b : Generic (internalOrder o) Z, ∃ b' : Generic (internalOrder o') I,
        (∀ x y, rootValue K Q' R' I x y ↔
          let z := factor_first (s.active_generic g W (m.evaluated g W).choose_spec.2.2.1)
          (Ext z).atPair (Dyadic.F z) (ck z x) (ck z y)) ∧
        ∃ j : Inclusion (extension B b) (extension B' b'), Function.Surjective j.j ∧
          (∀ t, j.j ((checkInclusion B b).j t) = (checkInclusion B' b').j t) ∧
          (∀ x, j.j (b.name x) = interpret (extension B' b') (j.j (filterObj B b)) ((checkInclusion B' b').j x)) ∧
          ∃ F, j.j F = filterObj B' b' ∧ ∀ x,
            j.j (interpret (extension B b) F ((checkInclusion B b).j x)) = b'.name x := by
  intro K e Z I
  have : Countable K.obj := extension_countable s.site (s.before g)
  obtain ⟨T',t,k⟩ := residual_slice s.it s.left s.right (fun _ i => (V.mem_succ _ _).mpr (.inl i))
  have v : Visible e (filterObj s.site (s.before g)) (segment V G Q) := filter_mem _ _
  obtain ⟨X,w⟩ := residual_set t s.here k e v (s.before_meets g)
  have y := segment_twice (G := G) s.left s.right (fun _ i => (V.mem_succ _ _).mpr (.inl i))
  have b : Generic (internalOrder (w.orderOn (cut_order s.it.orderOn s.right))) Z := by
    have aux {J} (r : Generic (internalOrder (cut_order s.it.orderOn s.right)) J)
        (u : segment V J Q = segment V G Q) :
        Generic (internalOrder (w.orderOn (cut_order s.it.orderOn s.right))) (imageFilter e J) := by
      obtain ⟨q,_,_,_,_,_⟩ := residual_slice_names s.it s.here s.left s.right
        (fun _ i => (V.mem_succ _ _).mpr (.inl i)) s.site (s.before g) (Cross.graph _) r u w
      exact q
    exact aux (s.after g) y
  obtain ⟨_,_,_,law,_,z,_⟩ := m.evaluated g W
  have b' := root_pull s' m' z
  obtain ⟨p,r⟩ := face_reveals s g w W law
  obtain ⟨p',r'⟩ := root_reveals s' m' z
  have eq : segment K I R' = I := by
    ext x
    exact ⟨fun t => t.1,fun h => ⟨h,h.1⟩⟩
  exact ⟨X,w,b,b',pulled_value s' m' z eq,views_iso (Cross.graph _) b (Cross.graph _) b'
    (p.trans p') (r'.trans r)⟩

end IU13B2.Dyadic.InternalTree.Loom
