import Inverse.Fusion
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

def observed (B G : Real M) (e j : N M) :=
  ∃ t w, Finite.Out B e (cp j t) (cp 1 w) ∧ InCyl G w

theorem observedD (u : RV A x) (a : RV A y) (l : Num A p) (m : Num A q) :
    D A (fun z => observed (x z) (y z) (p z) (q z)) := by
  apply D.exN
  apply D.exN
  let t := (Num.norm (V.last A)).up
  let w := Num.norm (V.last A.up)
  exact (Program.evalD u.up.up l.up.up (m.up.up.cp t) ((Num.const _).cp w)).and
    (inCylD a.up.up w)

theorem observed_open (a : observed B G i j) :
    ∃ n, ∀ X Y, Agree B X n → Agree G Y n → observed X Y i j := by
  obtain ⟨t,w,⟨v,k,l⟩,p⟩ := a
  exact ⟨plus (lo v) (lo w),fun _ _ u q => ⟨t,w,
    ⟨v,(Joint.verified_local (u.mono (leP _ _))).mp k,l⟩,p.transfer (q.mono (leQ _ _))⟩⟩

theorem generic_of_observed (g : ∀ e j, observed B G e j ∨
    ∃ n, ∀ X, Agree G X n → ¬observed B X e j) : OneGeneric B G := by
  intro p W c t j
  obtain ⟨e,h⟩ := Finite.compile c
  have d (X) : observed B X e j ↔ OpenAt W j X := by
    constructor
    · rintro ⟨k,w,v,a⟩
      exact ⟨w,(t _ _).mpr ⟨k,(h _ _).mp v⟩,a⟩
    rintro ⟨w,u,a⟩
    obtain ⟨k,v⟩ := (t _ _).mp u
    exact ⟨k,w,(h _ _).mpr v,a⟩
  rcases g e j with a|⟨n,u⟩
  · exact .inl ((d _).mp a)
  exact .inr ⟨n,fun x b v => u x b ((d _).mpr v)⟩

def trial (B : Real M) (s : N M) (X : Real M) :=
  (lo s = 0 ∧ observed B X (lo (hi s)) (hi (hi s))) ∨
  (lo s = 1 ∧ ∃ P Z, X = join P Z ∧ observed
    (cutAt B P Z (lo (hi s))) (share P Z (lo (hi (hi s))))
    (lo (hi (hi (hi s)))) (hi (hi (hi (hi s)))))

theorem trialD (B : Real M) : ChoiceDef M (trial B) := by
  intro Γ A s x l u
  apply ((l.lo.eq (Num.const 0)).and (observedD (RV.const B) u l.hi.lo l.hi.hi)).or
  apply (l.lo.eq (Num.const 1)).and
  apply D.exR
  apply D.exR
  let p := (RV.view (V.last A)).up
  let z := RV.view (V.last A.up)
  let t := l.up.up.hi
  exact (Representation.eqD u.up.up (p.join z)).and
    (observedD ((RV.const B).join (shareD p z t.lo)) (shareD p z t.hi.lo)
      t.hi.hi.lo t.hi.hi.hi)

theorem trialOpen (B : Real M) : OpenSeq (trial B) := by
  rintro i x (⟨t,h⟩|⟨t,P,Z,rfl,h⟩)
  · obtain ⟨n,p⟩ := observed_open h
    exact ⟨n,fun y b => .inl ⟨t,p _ y (fun _ _ => rfl) b⟩⟩
  obtain ⟨n,p⟩ := observed_open h
  refine ⟨ev n,fun y b => ?_⟩
  obtain ⟨Q,W,rfl⟩ := join_surj y
  obtain ⟨u,v⟩ := Energy.agree_parts b
  exact .inr ⟨t,Q,W,rfl,p _ _ (extend_join _ (forward_modulus u v _)) (forward_modulus u v _)⟩

theorem trial_base (B X : Real M) (e j : N M) :
    trial B (cp 0 (cp e j)) X ↔ observed B X e j := by
  simp [trial,Ne.symm nz]

theorem trial_cut (B P Z : Real M) (i j e k : N M) :
    trial B (cp 1 (cp i (cp j (cp e k)))) (join P Z) ↔
    observed (cutAt B P Z i) (share P Z j) e k := by
  simp only [trial,lo_cp,hi_cp,nz,false_and,false_or,true_and]
  constructor
  · rintro ⟨Q,W,h,v⟩
    obtain ⟨rfl,rfl⟩ := join_inj h
    exact v
  exact fun v => ⟨_,_,rfl,v⟩

end Inverse
