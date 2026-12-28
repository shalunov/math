import RelayObservedIso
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem open_quotient (u : Inclusion V E) (l : Inclusion E W₀)
    {Z : W₀.obj} (M : Presentation O) (g : Generic O G)
    {R' : IU11121.Forcing.Order E.toSets} (B : Presentation R')
    (b : Generic R' (imageFilter u G))
    {W : Stock (extension M g)} (U : Stock (extension B b))
    (y : OpenValues (nestedInclusion u l) Z a M g W)
    (d : ∃ H, Cut W₀ Z (l.j (u.j a)) H ∧ Visible l H (imageFilter u G))
    (ι : Inclusion (extension B b) (extension M g)) (s : Function.Surjective ι.j)
    (t : ∀ x, ι.j (b.name (u.j x)) = g.name x) :
    OpenValues l Z (u.j a) B b U := by
  obtain ⟨A,c,k⟩ := d
  obtain ⟨m,r,_,_⟩ := embed_extension B b k
  obtain ⟨j,h,p₀⟩ := y
  have eq (y) : m.j y = j.j (ι.j y) := by
    obtain ⟨x,v⟩ := as_name g (ι.j y)
    have e := ι.inj _ _ ((t x).trans v)
    rw [←e,t,r]
    exact ((h x _).mp ((readsBefore.only c).mpr rfl)).symm
  refine ⟨m,fun _ _ => (readsBefore.only c).trans (by rw [r]),?_⟩
  have step := iso_generic_pull ι s U W p₀
  have e : {x | observedAt W₀ Z (l.j (u.j a)) (m.j x)} =
      {x | observedAt W₀ Z (l.j (u.j a)) (j.j (ι.j x))} := by
    exact Set.ext fun x => by simp only [Set.mem_ofPred_eq,eq]
  rw [e]
  exact step

theorem open_through (M : Presentation O) (g : Generic O G)
    {M' : Presentation O'} (b : Generic O' I)
    {W : Stock (extension M g)} (U : Stock (extension M' b))
    {B : E.obj} (e : Inclusion V E) (y : OpenValues e B z M' b U)
    (v : reveals V G I) (w : reveals V I G)
    {F : E.obj} (c : ∃ H, Cut E F (e.j a) H ∧ Visible e H G)
    (d : DyadicTables T D a M g W) (u₀ : permitted V T a G u) (v₀ : permitted V T a G p)
    (j : linked V D a G u p)
    (vis : ∃ H, Cut E B (e.j z) H ∧ Visible e H I)
    (in₀ : answersAt E F B (e.j a) (e.j z) (e.j u)) :
    answersAt E F B (e.j a) (e.j z) (e.j p) := by
  obtain ⟨A,s⟩ := w (checkInclusion M' b) (filterObj M' b) (filter_mem M' b)
  obtain ⟨H,k,r⟩ := c
  obtain ⟨Y,k',r'⟩ := vis
  obtain ⟨ι,τ,_,_,m⟩ := observed_iso M g M' b v w s
  obtain ⟨n,t,h⟩ := y
  have eq (x) : n.j ((checkInclusion M' b).j x) = e.j x := by
    obtain ⟨p,p₀⟩ := labels_total V M'.carrier x
    rw [show (checkInclusion M' b).j x = b.name p from check_eq _ _ p₀]
    exact ((t _ _).mp ((readsBefore.only k').mpr (checked_image M' b r' p₀)))
  have e₀ := visible_unique _ (seen_map _ n eq s) r
  have q (x) : n.j (ι.j (g.name x)) = interpret E H (e.j x) := by
    rw [m,interpret_lift,e₀,eq]
  obtain ⟨r₀,b₀,h₀⟩ := in₀
  have t₀ : ι.j (g.name u) ∈ {x | observedAt E B (e.j z) (n.j x)} := by
    change observedAt E B (e.j z) (n.j (ι.j (g.name u)))
    rw [q,(readsBefore.only k).mp b₀]
    exact h₀
  have ord := (iso_stock_order ι τ W U _ _).mp
    ⟨d.names _ u₀,d.names _ v₀,(d.compares _ _ u₀ v₀).mpr j⟩
  exact ⟨_,(readsBefore.only k).mpr (q p).symm,h.weaker _ t₀ _ ord⟩

end IU13B2.Dyadic.InternalTree.Loom
