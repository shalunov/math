import IU222Calibration
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y : Real M → Real M} {U : N M → Real M → Prop}
  {t w v : N M}

/-- U is readable at depth j using just the observation and the first
j input bits. -/
def Adapted (P : Real M → Prop) (X Y : Real M → Real M) (U : N M → Real M → Prop) :=
  ∀ j r s, P r → P s → Y r = Y s → Agree (X r) (X s) j → (U j r ↔ U j s)

def FirstHit (P : Real M → Prop) (X Y : Real M → Real M) (U : N M → Real M → Prop)
    (t w : N M) (r : Real M) :=
  History P X w r ∧ w = Cyl (X r) (lo w) ∧
    Lookup t (join (Y r) (X r)) = 1 ∧ lo t ≤ lo w ∧ U (lo w) r ∧
      ∀ j, j < lo w → lo t ≤ j → ¬U j r

theorem firstD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (u : ChoiceDef M U) (t : N M) : ChoiceDef M (FirstHit P X Y U t) := by
  intro Γ A w r a f
  let i := Num.norm (V.last A)
  exact (histD p x a f).and ((a.eq (cylD (x f) a.lo)).and
    (((lookupD (Num.const _) ((y f).join (x f))).eq (Num.const _)).and
      (((Num.const _).le a.lo).and ((u a.lo f).and
        (D.allN ((i.lt a.lo.up).imp (((Num.const _).le i).imp (u i f.up).neg)))))))

theorem first_measured (u : Adapted P X Y U) (t w : N M) :
    MeasuredBy (History P X w) Y (FirstHit P X Y U t w) := by
  have f (r s : Real M) (h : History P X w r) (l : History P X w s) (e : Y r = Y s)
      (g : FirstHit P X Y U t w r) : FirstHit P X Y U t w s := by
    obtain ⟨_,a,v,c,z,d⟩ := g
    have b := h.2.same l.2
    refine ⟨l,a.trans (cyl_eq b),?_,c,(u _ r s h.1 l.1 e b).mp z,?_⟩
    · rw [← e,Lookup,← cyl_eq (join_agree (show Agree (Y r) (Y r) (lo t) from by intro i _; rfl)
        (b.mono c))]
      exact v
    intro i m j v
    exact d _ m j ((u _ r s h.1 l.1 e (b.mono (.inr m))).mpr v)
  exact ⟨fun _ => And.left,fun r s h l e => ⟨f r s h l e,f s r l h e.symm⟩⟩

theorem first_unique {r : Real M} (h : FirstHit P X Y U t w r)
    (g : FirstHit P X Y U t v r) : w = v := by
  obtain ⟨_,e,_,c,z,d⟩ := h
  obtain ⟨_,f,_,l,u,x⟩ := g
  have b := anti ((total _ _).resolve_right (fun y => d _ y l u))
    ((total _ _).resolve_right (fun y => x _ y c z))
  exact e.trans ((congrArg (Cyl (X r)) b).trans f.symm)

def Often (U : N M → Real M → Prop) (r : Real M) :=
  ∀ i, ∃ j, i ≤ j ∧ U j r

theorem oftenD (u : ChoiceDef M U) : Region M (Often U) := by
  intro Γ A r v
  let i := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  exact D.allN (D.exN ((i.le j).and (u j v.up.up)))

theorem first_exists (u : ChoiceDef M U) {r : Real M} (g : P r)
    (e : Lookup t (join (Y r) (X r)) = 1) (h : Often U r) :
    ∃ w, FirstHit P X Y U t w r := by
  let i := Num.norm (V.root M)
  obtain ⟨m,⟨c,v⟩,f⟩ := Machine.least (P:=fun m => lo t ≤ m ∧ U m r)
    (((Num.const _).le i).and (u i (RV.const _))) (h _)
  refine ⟨Cyl (X r) m,⟨g,own _ _⟩,?_⟩
  have z : lo (Cyl (X r) m) = m := lo_tab _ _
  rw [z]
  exact ⟨rfl,e,c,v,fun i j y g => f i j ⟨y,g⟩⟩

end IU222FO.Decode
