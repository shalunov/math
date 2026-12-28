import RelayLedgerBuild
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

theorem narrow_checked (m : V.sub Q P) (u : Checked V P x v) : Checked V Q x v := by
  obtain ⟨T,k,r⟩ := u
  refine ⟨T,?_,r⟩
  intro y w h
  refine ⟨?_,(k _ _ h).2⟩
  intro z i
  obtain ⟨q,j,l⟩ := (k _ _ h).1 _ i
  exact ⟨q,j,fun p h₀ => l _ (m p h₀)⟩

theorem narrow_generic (M : Presentation O) (g : Generic O G)
    (m : V.sub M.carrier P) (n : genericLabel V P N) : g.name N = filterObj M g := by
  apply extensional M g
  intro z
  rw [g.members,filter_mem]
  constructor
  · rintro ⟨u,p,h,j,rfl⟩
    exact ⟨p,h,check_eq M g (narrow_checked m (n.2 _ _ j))⟩
  rintro ⟨p,h,rfl⟩
  obtain ⟨u,j⟩ := n.1 _ (m _ ((M.valid _).mpr (g.valid _ h)))
  exact ⟨u,p,h,j,(check_eq M g (narrow_checked m (n.2 _ _ j))).symm⟩

theorem wide_join (M : Presentation O) (g : Generic O G)
    (m : V.sub M.carrier P) (h : joinCode V P x y z) :
    g.name z = (extension M g).pair (g.name x) (g.name y) := by
  obtain ⟨q,t⟩ := join_code V M.carrier x y
  refine Eq.trans ?_ (t.read M g)
  apply extensional M g
  intro b
  rw [g.members,g.members]
  refine exists_congr fun a => exists_congr fun p => and_congr_right fun s =>
    and_congr_left fun _ => ?_
  have i := (M.valid _).mpr (g.valid _ s)
  refine (h _).trans (Iff.trans ?_ (t _).symm)
  constructor
  · rintro ⟨l,_,u|u⟩
    · exact ⟨_,i,.inl ((ordered_inj (M := V) u).1 ▸ rfl)⟩
    exact ⟨_,i,.inr ((ordered_inj (M := V) u).1 ▸ rfl)⟩
  rintro ⟨l,w,e⟩
  exact ⟨l,m _ w,e⟩

theorem across_prefixes (V : ZFCModel.{0}) (P x : V.obj) :
    ∃ u, ∀ {O : IU11121.Forcing.Order V.toSets} (M : Presentation O) {G} (g : Generic O G),
      V.sub M.carrier P →
        g.name u = (extension M g).ordered (filterObj M g) ((checkInclusion M g).j x) := by
  obtain ⟨N,n⟩ := generic_label V P
  obtain ⟨u,b,c,d,i,k,j,l⟩ := slot_param V P N x
  refine ⟨u,?_⟩
  intro O M G g m
  rw [wide_join M g m l,wide_join M g m j,wide_join M g m k,
    narrow_generic M g m n,←check_eq M g (narrow_checked m i)]
  rfl

end IU13B2.Dyadic.InternalTree.Loom
