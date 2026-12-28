import RelayAlongName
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

theorem slot_graph (s : Cross.Stage V P L T D₀ Q R a)
    (g : Generic (internalOrder s.it.orderOn) G) (W : Stock (s.world g))
    (M : Presentation (tripleOrder W)) :
    let E := s.world g
    let u := checkInclusion s.site (s.before g)
    ∃ N, ∀ p, V.mem p R → ∀ y, E.mem y M.carrier →
      (E.atPair N (u.j p) y ↔ ∃ i, V.atPair p a i ∧
        IU11121.Forcing.Refines (tripleOrder W) ((s.before g).name i) y) := by
  intro E u
  obtain ⟨H,t,i⟩ := ground_transitive_cover V R
  obtain ⟨_,f,r⟩ := Read.evaluate (trans_image u t) (filterObj s.site (s.before g))
  have value (x) (m : V.mem x H) : E.atPair f (u.j x) ((s.before g).name x) := by
    have z := (u.mem _ _).mpr m
    have l : E.app f (u.j x) = (s.before g).name x :=
      ((interprets E _ _).choose_spec _ _ _ r z).trans (interpret_name s.site (s.before g) x)
    exact l ▸ (r.map.2 _ z).2
  obtain ⟨N,b⟩ := E.relate (u.j R) M.carrier (push (u.j a) (push (u.j H) (push f (E.env M.edges))))
    (fun q => ∃ v w, E.atPair (q 0) (q 2) v ∧ E.mem v (q 3) ∧
      E.atPair (q 4) v w ∧ E.atPair (q 5) w (q 1)) (by int16410)
  refine ⟨_,fun p m y n => (b.2 _ _ ((u.mem _ _).mpr m) n).trans ?_⟩
  constructor
  · rintro ⟨v,w,d,h,l,z⟩
    obtain ⟨x,k,rfl⟩ := (u.members _ _).mp h
    obtain rfl := (map_at r.map (value _ k)).symm.trans (map_at r.map l)
    exact ⟨_,(u.graph _ _ _).mp d,(M.edge _ _).mp z⟩
  rintro ⟨x,d,h⟩
  have k := (Fragment.components t (t _ (t _ i _ m) _ d)).2
  exact ⟨_,_,(u.graph _ _ _).mpr d,(u.mem _ _).mpr k,value _ k,(M.edge _ _).mpr h⟩

theorem along_visible {s : Cross.Stage V P L T D₀ Q R a} {g : Generic (internalOrder s.it.orderOn) G}
    {W : Stock (s.world g)} {F : Set (s.world g).obj}
    (h : DyadicTables T D₀ a s.site (s.before g) W) (t : Generic (tripleOrder W) F)
    {e : Inclusion V E} {B : E.obj} (m : Visible e B (alongClosure s g F)) :
    ∃ j : Inclusion (s.world g) E, (∀ x, j.j ((checkInclusion s.site (s.before g)).j x) = e.j x) ∧
      ∃ Z, Visible j Z F := by
  obtain ⟨C,c⟩ := visible_segment m Q
  rw [along_segment h t] at c
  obtain ⟨j,_,eq,_⟩ := embed_extension s.site (s.before g) c
  obtain ⟨M⟩ := triple_presentation W
  obtain ⟨N,n⟩ := slot_graph s g W M
  obtain ⟨Z,z⟩ := E.cut (j.j M.carrier) (push B (E.env (j.j N)))
    (fun q => ∃ p, E.mem p (q 1) ∧ E.atPair (q 2) p (q 0)) (by int16410)
  refine ⟨j,eq,Z,fun y => (z _).trans ?_⟩
  constructor
  · rintro ⟨i,p,a,b⟩
    obtain ⟨x,d,rfl⟩ := (j.members _ _).mp i
    obtain ⟨q,k,rfl⟩ := (m _).mp a
    rw [← eq] at b
    exact ⟨_,(along_slots h t x).mpr ⟨_,k,(n _ k.1 _ d).mp ((j.graph _ _ _).mp b)⟩,rfl⟩
  rintro ⟨x,d,rfl⟩
  obtain ⟨p,a,b⟩ := (along_slots h t x).mp d
  have k := (M.valid _).mpr (t.valid _ d)
  refine ⟨(j.mem _ _).mpr k,_,(m _).mpr ⟨_,a,rfl⟩,?_⟩
  rw [← eq]
  exact (j.graph _ _ _).mpr ((n _ a.1 _ k).mpr b)

end IU13B2.Dyadic.InternalTree.Loom
