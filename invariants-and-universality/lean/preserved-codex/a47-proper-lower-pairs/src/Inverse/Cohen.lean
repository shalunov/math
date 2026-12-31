import Inverse.Trials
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

theorem hold_mask (d : i ≠ j) (n : N M)
    (a : Agree (share P Z j) Y (plus (plus i j) n)) :
    ∃ Q W, Agree (join P Z) (join Q W) n ∧ share Q W i = share P Z i ∧ share Q W j = Y := by
  rcases total i j with l|l
  · obtain ⟨Q,W,f,g,u,v⟩ := masks_open (P:=P) (Z:=Z) (n:=n) (l.resolve_left d)
      (X:=share P Z i) (fun _ _ => rfl) (a.mono (monoL n (leP _ _)))
    exact ⟨Q,W,(Energy.join_agree f g).mono (leP _ _),u,v⟩
  obtain ⟨Q,W,f,g,u,v⟩ := masks_open (P:=P) (Z:=Z) (n:=n) l
    (a.mono (monoL n (leQ _ _))) (Y:=share P Z i) (fun _ _ => rfl)
  exact ⟨Q,W,(Energy.join_agree f g).mono (leP _ _),v,u⟩

def simultaneousGeneric (B P Z : Real M) :=
  OneGeneric B (join P Z) ∧ ∀ i j, i ≠ j → OneGeneric (cutAt B P Z i) (share P Z j)

/-- Meet the base requirements and all ordered pairs of coordinates
in a single internal construction, without an external countable list. -/
theorem generic_masks (B : Real M) : ∃ P Z, simultaneousGeneric B P Z := by
  obtain ⟨X,u⟩ := fusion (trialD B) (trialOpen B)
  obtain ⟨P,Z,rfl⟩ := join_surj X
  refine ⟨P,Z,?_,fun i j d => ?_⟩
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

variable {G₀ : M.obj} {s₀ : Γ → M.obj}

def crow (Q Y X : Real M) (G₀ : M.obj) :=
  genericCut Q Y X ∧ (∀ i, genericCut Q Y (entry M G₀ i)) ∧
  ∀ i j, i ≠ j → degree (join (entry M G₀ i) (entry M G₀ j)) = degree Y ∧
    glb (entry M G₀ i) (entry M G₀ j) X

def hasCrow (Q Y : Real M) := ∃ X G₀, crow Q Y X G₀

theorem genCutD (a : RV A x) (b : RV A y) (c : RV A z) :
    D A (fun w => genericCut (x w) (y w) (z w)) := by
  apply (D.TLe a c).and
  apply (D.TLe c b).and
  apply (D.TLe b c).neg.and
  apply D.exR
  apply D.exR
  let r := (RV.view (V.last A)).up
  let t := RV.view (V.last A.up)
  exact ((V.degree r).eq (V.degree c.up.up)).and
    (((V.degree (r.join t)).eq (V.degree b.up.up)).and (genericD r t))

theorem crowD (a : RV A x) (b : RV A y) (c : RV A z) (s : IU823FO.V A s₀) :
    D A (fun w => crow (x w) (y w) (z w) (s₀ w)) := by
  apply (genCutD a b c).and
  apply D.and
  · apply D.allN
    exact genCutD a.up b.up (entryD s.up (Num.norm (V.last A)))
  apply D.allN
  apply D.allN
  let i := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  let u := entryD s.up.up i
  let v := entryD s.up.up j
  exact (i.eq j).neg.imp (((V.degree (u.join v)).eq (V.degree b.up.up)).and
    (glbD u v c.up.up))

theorem hasCrowD : BiRegion M (hasCrow (M:=M)) := by
  intro Γ A x y a b
  apply D.exR
  apply D.ex
  exact crowD a.up.up b.up.up (RV.view (V.last A)).up (V.last _)

theorem genCut_chg (h : genericCut Q Y C) (e : degree Y = degree Z) : genericCut Q Z C := by
  obtain ⟨u,l,s,b,g,v,t,p⟩ := h
  have a := ((degree_eq _ _).mp e).1
  exact ⟨u,l.trans a,fun q => s (a.trans q),b,g,v,t.trans e,p⟩

theorem crow_closed : degreeClosed (hasCrow (M:=M)) := by
  rintro q y z e ⟨m,d,u,v,t⟩
  exact ⟨m,d,genCut_chg u e,fun i => genCut_chg (v i) e,fun i j p =>
    ⟨(t i j p).1.trans e,(t i j p).2⟩⟩

/-- The common-meet configuration on a cone for C. No hidden-base
conclusion is built into the genericity used here. -/
theorem generic_rows (ad : AD M) (Q : Real M) : OnCone (hasCrow Q) := by
  apply cone_of_cofinal ad _ (fun v => hasCrowD (RV.const Q) v) (crow_closed Q)
  intro r
  let B := join Q r
  obtain ⟨P,Z,p,d⟩ := generic_masks B
  have v : TLe Q B := join_l _ _
  have b : genericCut Q (top B P Z) B := ⟨v,join_l _ _,
    fun x => generic_strict p ((join_r _ _).trans x),_,_,rfl,rfl,p⟩
  have a (i) : genericCut Q (top B P Z) (cutAt B P Z i) :=
    ⟨v.trans (join_l _ _),cutAt_le _ _ _ _,mask_proper (d i _ (ne_of_lt (next _))),
      _,_,rfl,presentation _ _ _ (ne_of_lt (next _)),d _ _ (ne_of_lt (next _))⟩
  have t : ChoiceDef M (fun i x => x = cutAt B P Z i) :=
    fun i x => Representation.eqD x ((RV.const B).join (shareD (RV.const P) (RV.const Z) i))
  obtain ⟨D₀,w⟩ := real_choice ad (P:=fun i x => x = cutAt B P Z i) t (fun _ => ⟨_,rfl⟩)
  refine ⟨_,(join_r _ _).trans (join_l _ _),_,D₀,b,fun i => ?_,fun i j e => ?_⟩
  · rw [w i]; exact a i
  rw [w i,w j]
  exact ⟨mask_join _ _ _ e,mask_meet (d _ _ e)⟩

end Inverse
