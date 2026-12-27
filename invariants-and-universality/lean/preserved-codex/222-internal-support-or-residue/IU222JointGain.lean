import IU222DiffuseStripes

open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4800

open IU223FO.Slice
variable {G : M.obj} {x C E : Real M} {n : N M} {P : Real M → Prop}
variable {F : N M → Real M → Prop}

/-- Joint mass on a particular input cell and observation test,
restricted to an arbitrary definable subevent. -/
def Joint (P : Real M → Prop) (F : N M → Real M → Prop)
    (w l u : N M) (r : Real M) := P r ∧ Cyl r l = u ∧ F w r

def Scarce (P : Real M → Prop) (F : N M → Real M → Prop)
    (m l b : N M) (r : Real M) :=
  P r ∧ ∃ w, Level m w ∧ F w r ∧ Thin (Joint P F w l (Cyl r l)) (plus b l)

theorem scarceD (p : Region M P) (d : ChoiceDef M F) (m l b : N M) :
    Region M (Scarce P F m l b) := by
  intro Γ A r a
  apply D.and (p a)
  apply D.exN
  let w := Num.norm (V.last A)
  apply D.and (levelD (Num.const _) w)
  apply D.and (d w a.up)
  let z := RV.view (V.last A.up.up)
  exact thinD (Num.const _) ((p z).and
    (((cylD z (Num.const _)).eq (cylD a.up.up.up (Num.const _))).and (d w.up.up z)))

/-- High conditional mass for *all* successful tests simultaneously.
One bad test on a correctly classified input cell pays for that entire
cell off the error set. This avoids multiplying the error by the
number of possible output labels. -/
theorem frequent (ad : AD M) (p : Region M P) (d : ChoiceDef M F) (m b : N M) :
    ∃ l, Thin (Scarce P F m l (S b)) b := by
  obtain ⟨H,l,h⟩ := word_tests ad d m (S b)
  let R := fun u r => Cyl r l = u ∧ Scarce P F m l (S b) r ∧ ¬Mistake F H m l r
  have rd : ChoiceDef M R := fun u r =>
    ((cylD r (Num.const _)).eq u).and
      ((scarceD p d m l (S b) r).and (mistakeD d H m l r).neg)
  have cell (u : N M) : Thin (R u) (plus (S b) l) := by
    by_cases a : ∃ r, R u r
    · obtain ⟨r,e,⟨_,w,hw,t,v⟩,q⟩ := a
      apply v.sub
      rintro z ⟨f,y,o⟩
      exact ⟨y.1,f.trans e.symm,test_transfer q o (cyl_agree (e.trans f.symm)) hw t⟩
    obtain ⟨B,c⟩ := mark_set (M:=M) (fun i _ => i < 0)
      ((Num.norm (V.root M)).lo.lt (Num.const _))
    refine ⟨B,(bound_iff _ _).mpr ?_,fun r t => (a ⟨r,t⟩).elim⟩
    intro j
    have e : ∀ w, ¬ IU821FO.Hit B (plus (S b) l) j w := by
      rintro _ ⟨r,_,w,_,v,t⟩
      exact lt0 _ ((c _ _).mp v)
    rw [charge,(Card.zero e).value,zero_stretch]
    exact zle _
  have small := word_union (m:=l) (k:=S b) ad rd (fun i _ => cell i)
  exact ⟨l,(h.either small).sub fun r hr =>
    if t : Mistake F H m l r then .inl t else .inr ⟨_,⟨r,rfl⟩,rfl,hr,t⟩⟩

/-- A dyadic obstruction to a density bounded by 2^k on P. Marginals
use all labels and the unrestricted law. The joint test on the left
may be restricted even to a proper positive part of one stripe. -/
def Gain (P : Real M → Prop) (F : N M → Real M → Prop) (k : N M)
    (r s : Real M) :=
  ∃ m l b, Thin (F (Cyl s m)) (plus k b) ∧
    ¬ Thin (Joint P F (Cyl s m) l (Cyl r l)) (plus b l)

theorem gainD (p : Region M P) (d : ChoiceDef M F) {r s : Γ → Real M} {k : Γ → N M}
    (t : Num A k) (a : RV A r) (c : RV A s) :
    D A (fun u => Gain P F (k u) (r u) (s u)) := by
  apply D.exN; apply D.exN; apply D.exN
  let m := (Num.norm (V.last A)).up.up
  let l := (Num.norm (V.last A.up)).up
  let b := Num.norm (V.last A.up.up)
  let w := cylD c.up.up.up m
  let z := RV.view (V.last A.up.up.up.up)
  exact (thinD (t.up.up.up.add b) (d w.up.up z)).and
    (thinD (b.add l) ((p z).and (((cylD z l.up.up).eq
      (cylD a.up.up.up l).up.up).and (d w.up.up z)))).neg

def Wins (P : Real M → Prop) (G : M.obj) (E : Real M) (n k : N M) (r : Real M) :=
  P r → ∀ y, GoodAt G E r y → ∀ i, i < n → Gain P (Seen G E n) k r (stripe y i)

theorem winsD (p : Region M P) (G : M.obj) (E : Real M) (n : N M) :
    ChoiceDef M (Wins P G E n) := by
  intro Γ A k r b a
  apply D.imp (p a)
  apply allR
  let v := RV.view (V.last A)
  apply D.imp (goodD G E a.up v)
  apply D.allN
  let i := Num.norm (V.last A.up)
  exact (i.lt (Num.const _)).imp
    (gainD p (seenD G E n) b.up.up a.up.up (stripeD v.up i))

theorem wins_thin (ad : AD M) (o : Obstruction x n G C E) (p : Region M P)
    (k b : N M) : Thin (fun r => ¬ Wins P G E n k r) b := by
  obtain ⟨m,d⟩ := uniform_diffusion ad o (plus k (S b))
  obtain ⟨l,h⟩ := frequent ad p (seenD G E n) m b
  apply h.sub
  intro r bad
  apply byContradiction
  intro no
  apply bad
  intro hr y u i j
  let s := stripe y i
  refine ⟨m,l,S b,d _ ⟨s,rfl⟩,fun v => no ?_⟩
  exact ⟨hr,Cyl s m,⟨s,rfl⟩,⟨y,u,i,j,own _ _⟩,v⟩

/-- On every internal event, almost every observed stripe violates
every fixed density bound, with both tests actual finite cylinders. -/
theorem unbounded_gain (ad : AD M) (o : Obstruction x n G C E) (p : Region M P) :
    AE M (fun r => P r → ∀ y, GoodAt G E r y →
      ∀ i, i < n → ∀ k, Gain P (Seen G E n) k r (stripe y i)) := by
  have d : ChoiceDef M (Wins P G E n) := winsD p G E n
  have q : Region M (fun r => ∀ k, Wins P G E n k r) := by
    intro Γ A r a
    apply D.allN
    exact d (Num.norm (V.last _)) a.up
  have a : AE M (fun r => ∀ k, Wins P G E n k r) := by
    apply (raw_law ad q).mpr
    intro b
    exact (thin_sum (F:=fun k r => ¬ Wins P G E n k r) (k:=b) ad
      (fun k r => (d k r).neg) (fun i => wins_thin ad o p i _)).sub
        (fun _ t => not_forall.mp t)
  exact a.imp fun _ h hr y u i j k => h k hr y u i j

end IU222FO.Decode
