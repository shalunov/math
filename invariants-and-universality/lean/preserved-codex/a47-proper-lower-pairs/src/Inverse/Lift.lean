import Inverse.Sections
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

/-- Pull back a dense requirement on two input streams along each
successive pair of delay masks. -/
def lifted (B : Real M) (i : N M) (X : Real M) :=
  ∃ P Z, X = join P Z ∧
    OpenAt B (hi i) (join (share P Z (lo i)) (share P Z (S (lo i))))

theorem liftedD (B : Real M) : ChoiceDef M (lifted B) := by
  intro Γ A i x a b
  apply D.exR
  apply D.exR
  let p := (RV.view (V.last A)).up
  let z := RV.view (V.last A.up)
  let k := a.lo.up.up
  exact (Representation.eqD b.up.up (p.join z)).and (openD (RV.const B)
    a.hi.up.up ((shareD p z k).join (shareD p z k.s)))

theorem liftedOpen (B : Real M) : OpenSeq (lifted B) := by
  rintro i x ⟨P,Z,rfl,h⟩
  obtain ⟨n,b⟩ := localBank B _ _ h
  refine ⟨ev n,fun y e => ?_⟩
  obtain ⟨Q,W,rfl⟩ := join_surj y
  obtain ⟨u,v⟩ := Energy.agree_parts e
  exact ⟨Q,W,rfl,b _ ((Energy.join_agree (forward_modulus u v _)
    (forward_modulus u v _)).mono (leP _ _))⟩

theorem liftedDense (d : Dense B) : widespread (lifted B) := by
  intro i x n
  obtain ⟨P,Z,rfl⟩ := join_surj x
  obtain ⟨y,e,v⟩ := widespreadBank d (hi i) (join (share P Z (lo i)) (share P Z (S (lo i))))
    (ev (plus (lo i) n))
  obtain ⟨U,V,rfl⟩ := join_surj y
  obtain ⟨u,t⟩ := Energy.agree_parts e
  obtain ⟨Q,W,b,c,rfl,rfl⟩ := masks_open (next _) u t
  exact ⟨join Q W,(Energy.join_agree b c).mono (leP _ _),Q,W,rfl,v⟩

theorem liftedAll (a : ∀ k, lifted B k (join P Z)) (i : N M) :
    AllOpen B (join (share P Z i) (share P Z (S i))) := by
  intro j
  obtain ⟨Q,W,h,v⟩ := a (cp i j)
  obtain ⟨rfl,rfl⟩ := join_inj h
  simpa only [lo_cp,hi_cp] using v

theorem decide_trials (u : ∀ k, trial B k (join P Z) ∨
    ∃ n, ∀ Y, Agree (join P Z) Y n → ¬trial B k Y) :
    simultaneousGeneric B P Z := by
  refine ⟨?_,fun i j d => ?_⟩
  · apply generic_of_observed
    intro e k
    rcases u (cp 0 (cp e k)) with v|⟨n,h⟩
    · exact .inl ((trial_base _ _ _ _).mp v)
    exact .inr ⟨n,fun Y a t => h Y a ((trial_base _ _ _ _).mpr t)⟩
  apply generic_of_observed
  intro e k
  rcases u (cp 1 (cp i (cp j (cp e k)))) with v|⟨n,h⟩
  · exact .inl ((trial_cut _ _ _ _ _ _ _).mp v)
  refine .inr ⟨plus (plus i j) n,fun Y a t => ?_⟩
  obtain ⟨Q,W,b,l,r⟩ := hold_mask d n a
  apply h _ b
  apply (trial_cut _ _ _ _ _ _ _).mpr
  rw [cutAt,l,r]
  exact t

/-- The base and all mask pairs can simultaneously meet independent
dense families in addition to all relative 1-genericity requirements. -/
theorem choose_masks (B : Real M) (du : Dense U) (dv : Dense V) :
    ∃ P Z, simultaneousGeneric B P Z ∧ AllOpen U (join P Z) ∧
      ∀ i, AllOpen V (join (share P Z i) (share P Z (S i))) := by
  let F := mixOpen (OpenAt U) (lifted V)
  have a : ChoiceDef M F :=
    mixD (fun i y => openD (RV.const U) i y) (liftedD V)
  have b : OpenSeq F := mixLocal (localBank U) (liftedOpen V)
  have c : widespread F := mixDense (widespreadBank du) (liftedDense dv)
  obtain ⟨x,u⟩ := fusion (mixD (trialD B) a) (mixLocal (trialOpen B) b)
  obtain ⟨P,Z,rfl⟩ := join_surj x
  have t (i) : F i (join P Z) := by
    rcases u (cp 1 i) with v|⟨n,h⟩
    · exact (mixOne _ _ _ _).mp v
    obtain ⟨y,p,q⟩ := c i (join P Z) n
    exact (h y p ((mixOne _ _ _ _).mpr q)).elim
  refine ⟨P,Z,decide_trials ?_,fun j => (mixZero _ _ _ _).mp (t (cp 0 j)),
    liftedAll (fun k => (mixOne _ _ _ _).mp (t (cp 1 k)))⟩
  intro k
  rcases u (cp 0 k) with v|⟨n,h⟩
  · exact .inl ((mixZero _ _ _ _).mp v)
  exact .inr ⟨n,fun Y p q => h Y p ((mixZero _ _ _ _).mpr q)⟩

end Inverse
