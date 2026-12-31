import Inverse.Absorption
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {F L : Real M → M.obj} {H : M.obj}

/-- Incidence graph of the translated degree fibers. Unlike a map on
representatives, F has no given choice of an output tape. -/
theorem rootGraph (f : DegreeMap F) (P : Real M) :
    ∃ D, ∀ a r, Member M D a r ↔ F a = degree (join P r) := by
  let R := M.power M.omega
  let B := M.sUnion (M.pair (M.power R) R)
  let Q := fun z => ∃ a r : Real M, z = M.ordered (degree a) r.v ∧ F a = degree (join P r)
  have d : D (base M) Q := by
    apply D.exR
    apply D.exR
    let a := (RV.view (V.last (base M))).up
    let r := RV.view (V.last (base M).up)
    exact ((V.root M).up.up.eq ((V.degree a).ord r.v)).and
      ((f.1.graph a).eq (V.degree ((RV.const P).join r)))
  obtain ⟨D,w⟩ := sep (M.power (M.power B)) d
  refine ⟨D,fun a r => ?_⟩
  rw [Member,w]
  constructor
  · rintro ⟨_,b,s,e,h⟩
    obtain ⟨u,v⟩ := op_inj (M:=M) e
    rw [f.2.2 _ _ u,Real.ext v]
    exact h
  intro h
  refine ⟨pair_bound ?_ ?_,_,_,rfl,h⟩
  · apply (M.union_spec _ _).mpr
    refine ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),(M.power_spec _ _).mpr ?_⟩
    intro y p
    obtain ⟨b,rfl,_⟩ := (degree_spec a y).mp p
    exact (M.power_spec _ _).mpr b.sub
  exact (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),
    (M.power_spec _ _).mpr r.sub⟩

/-- A translated full image cannot be covered above some degree by
one open set of mass strictly below one. -/
theorem noCover (h : translated F P) (d : ∀ a r, Member M H a r ↔ F a = degree (join P r))
    (l : k < pow n) : ¬ OuterCap M H n k := by
  rintro ⟨b,U,u,v⟩
  obtain ⟨V,_,a,w⟩ := canonical_open U
  obtain ⟨r,⟨y,m,e⟩,q⟩ := ((h b).both (random_ae V)).exists_mem
  obtain ⟨i,t⟩ := Exit.positive_closed_recurrence (TLe.refl V) l
    (cap_mono (fun x => (a x).mp) v) q
  obtain ⟨c,z⟩ := Exit.tail_same r i
  exact (w _).mp t (u y m _ ((d _ _).mpr (e.trans
    (join_eq_degree (rfl : degree P = _) ((degree_eq _ _).mpr ⟨z,c⟩)))))

theorem rootAt (ad : AD M) (f : DegreeMap F) (h : translated F P) :
    ∃ c, ∀ Y, TLe c Y → ∀ X, TLe (jump X) Y →
      ∃ Z, MartinLof X Z ∧ F Y = degree (join P Z) := by
  obtain ⟨D,d⟩ := rootGraph f P
  obtain ⟨c,q⟩ := reverse_step (ad_choice ad) D (decide_ad ad D)
  refine ⟨c,fun Y y X x => ?_⟩
  apply Classical.byContradiction
  intro g
  obtain ⟨U,_,_,u,b,_,_,_,_,_,w⟩ := universal_first X
  obtain ⟨a,p,z⟩ := jump_names u
  obtain ⟨l,v,t⟩ := u
  apply noCover h d (Program.three_quarters M)
  refine q Y y _ _ ⟨U,?_,⟨⟨l,Computes.trans ((le_jump X).trans x) v,t⟩,
    ⟨a,Computes.trans x p,z⟩⟩,refine_cap b⟩
  exact fun r m => Classical.byContradiction fun j => g ⟨r,w r j,(d _ _).mp m⟩

theorem printed_roots (ad : AD M) (f : MapsDegrees M H) (v : doubleBound L)
    (h : translated (pull M H) P) :
    OnCone (fun X => ∃ Z, MartinLof (jump X) Z ∧ composed M H L X = degree (join P Z)) := by
  obtain ⟨c,q⟩ := rootAt ad (pull_degree f) h
  obtain ⟨b,t⟩ := v
  refine ⟨join b c,fun X x => ?_⟩
  obtain ⟨Y,e,m⟩ := t X ((join_l _ _).trans x)
  unfold composed
  rw [e]
  exact q Y ((((join_r b c).trans x).trans (le_jump _)).trans ((le_jump _).trans m)) _ m

end Inverse
