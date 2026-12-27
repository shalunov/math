import IU222WordTests
import S223Split

open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4800

open IU223FO.Slice IU823FO.Machine
variable {z y : Γ → Real M} {G : M.obj} {E C x : Real M} {n m : N M}

theorem goodD (G : M.obj) (E : Real M) (a : RV A z) (b : RV A y) :
    D A (fun t => GoodAt G E (z t) (y t)) :=
  (allOpenD (RV.const _) a).neg.and (relD (V.const _) a b)

/-- A cylinder hit by any of the actual unordered representatives. -/
def Seen (G : M.obj) (E : Real M) (n w : N M) (r : Real M) :=
  ∃ v, GoodAt G E r v ∧ ∃ i, i < n ∧ InCyl (stripe v i) w

theorem seenD (G : M.obj) (E : Real M) (n : N M) : ChoiceDef M (Seen G E n) := by
  intro Γ A w r a b
  apply D.exR
  let v := RV.view (V.last A)
  apply D.and (goodD G E b.up v)
  apply D.exN
  let i := Num.norm (V.last A.up)
  exact (i.lt (Num.const _)).and (inCylD (stripeD v.up i) a.up.up)

theorem seen_down {r s : Real M} {l : N M} (e : l ≤ m)
    (a : Seen G E n (Cyl s m) r) : Seen G E n (Cyl s l) r := by
  obtain ⟨v,h,i,t,j⟩ := a
  exact ⟨v,h,i,t,(own _ _).transfer (by rw [Cyl,lo_tab]; exact (agreeCyl j).mono e)⟩

/-- The existential label in every hit can be fixed through all
depths by an internal finite bound. No external finiteness is used. -/
theorem seen_limit (o : Obstruction x n G C E) {r s : Real M}
    (h : ∀ m, Seen G E n (Cyl s m) r) :
    ∃ v, GoodAt G E r v ∧ ∃ i, i < n ∧ stripe v i = s := by
  obtain ⟨v,t,_⟩ := h 0
  refine ⟨v,t,?_⟩
  apply byContradiction
  intro no
  let F := fun j i => ¬ bit (stripe v i) j = bit s j
  have d : SeqDef M F := fun j i =>
    ((bitD (stripeD (RV.const v) i) j).eq (bitD (RV.const s) j)).neg
  obtain ⟨l,b⟩ := cover_bound (P:=fun i => i < n) (fun i => i.lt (Num.const _))
    ⟨n,fun _ => id⟩ d (by
      intro i u
      apply byContradiction
      intro q
      exact no ⟨i,u,Real.by_bit fun j => not_not.mp fun a => q ⟨j,a⟩⟩)
  obtain ⟨w,p,i,u,e⟩ := h l
  have eq := Real.ext (o.borel.2.2 _ _ _ p.2 t.2)
  subst w
  obtain ⟨j,hj,f⟩ := b i u
  exact f ((agreeCyl e) j hj).symm

theorem seen_null (ad : AD M) (o : Obstruction x n G C E) (s : Real M) :
    Vanishes (fun r => ∀ m, Seen G E n (Cyl s m) r) := by
  let Q := fun r => ∀ v, GoodAt G E r v → ∀ i, i < n → degree (stripe v i) ≠ degree s
  have d : Region M Q := by
    intro Γ A r a
    apply allR
    let v := RV.view (V.last A)
    apply D.imp (goodD G E a.up v)
    apply D.allN
    let i := Num.norm (V.last A.up)
    exact (i.lt (Num.const _)).imp ((V.degree (stripeD v.up i)).eq (V.const _)).neg
  have t := (raw_law ad d).mp (o.atomless (degree s))
  intro k
  apply (t k).sub
  intro r h p
  obtain ⟨v,u,i,l,e⟩ := seen_limit o h
  exact p v u i l (congrArg degree e)

/-- Every output cylinder at one common depth has small probability
even when its label is chosen after observing the input. -/
theorem uniform_diffusion (ad : AD M) (o : Obstruction x n G C E) (k : N M) :
    ∃ m, ∀ w, Level m w → Thin (Seen G E n w) k := by
  let T := fun m s => ¬ Thin (Seen G E n (Cyl s m)) k
  have d : ChoiceDef M T := by
    intro Γ A i s a b
    apply D.neg
    exact thinD (Num.const _) (seenD G E n (cylD b a).up.up (RV.view (V.last A.up)))
  have a : AntitoneR T := fun _ _ l _ h t => h (t.sub (fun _ => seen_down l))
  have l (m) : Local m (T m) := by
    intro x y e
    unfold T
    rw [cyl_eq e]
    exact id
  apply byContradiction
  intro bad
  have e (m) : ∃ s, T m s := by
    apply byContradiction
    intro no
    apply bad
    refine ⟨m,?_⟩
    rintro _ ⟨s,rfl⟩
    exact not_not.mp (fun t => no ⟨s,t⟩)
  obtain ⟨s,v⟩ := nested d a l e
  obtain ⟨m,t⟩ := shrink_to_null ad (F:=fun m => Seen G E n (Cyl s m))
    (fun m r => seenD G E n (cylD (RV.const _) m) r)
    (fun _ _ l _ => seen_down l) (seen_null ad o s) k
  exact v m t

end IU222FO.Decode
