import IU222CountableTests
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {D₀ L R S₀ : Real M → Prop} {Y : Real M → Real M} {a b j : N M}

def fibre (D₀ : Real M → Prop) (Y : Real M → Real M) (w : N M) (s : Real M) :=
  D₀ s ∧ InCyl (Y s) w

def visit (D₀ L R : Real M → Prop) (Y : Real M → Real M) (a b m : N M) (r : Real M) :=
  Weigh (fibre D₀ Y (Cyl (Y r) m)) L R a b

def Returns (D₀ L R : Real M → Prop) (Y : Real M → Real M) (a b : N M) (r : Real M) :=
  ∀ i, ∃ m, i ≤ m ∧ visit D₀ L R Y a b m r

def Stopped (D₀ L R : Real M → Prop) (Y : Real M → Real M)
    (a b t w : N M) (r : Real M) :=
  fibre D₀ Y w r ∧ w = Cyl (Y r) (lo w) ∧ Lookup t (Y r) = 1 ∧ lo t ≤ lo w ∧
    visit D₀ L R Y a b (lo w) r ∧
      ∀ j, j < lo w → lo t ≤ j → ¬visit D₀ L R Y a b j r

theorem visitD (p : Region M D₀) (l : Region M L) (q : Region M R)
    (y : SignalD M Y) (a b : N M) : ChoiceDef M (visit D₀ L R Y a b) := by
  intro Γ A i r u v
  let s := RV.view (V.last A.up.up.up)
  exact weighD l q (S:=fun t => fibre D₀ Y (Cyl (Y (r t)) (i t))) a b
    ((p s).and (inCylD (y s) (cylD (y v) u).up.up.up.up))

theorem returnsD (p : Region M D₀) (l : Region M L) (q : Region M R)
    (y : SignalD M Y) (a b : N M) : Region M (Returns D₀ L R Y a b) := by
  intro Γ A r v
  let i := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  exact D.allN (D.exN ((i.le j).and (visitD p l q y a b j v.up.up)))

theorem stoppedD (p : Region M D₀) (l : Region M L) (q : Region M R)
    (y : SignalD M Y) (a b t : N M) : ChoiceDef M (Stopped D₀ L R Y a b t) := by
  intro Γ A w r u v
  let i := Num.norm (V.last A)
  let c := y v
  exact ((p v).and (inCylD c u)).and ((u.eq (cylD c u.lo)).and
    (((lookupD (Num.const _) c).eq (Num.const _)).and (((Num.const _).le u.lo).and
      ((visitD p l q y a b u.lo v).and (D.allN ((i.lt u.lo.up).imp
        (((Num.const _).le i).imp (visitD p l q y a b i v.up).neg)))))))

theorem stopped_full {w t : N M} {r s : Real M}
    (h : Stopped D₀ L R Y a b t w r) (v : fibre D₀ Y w s) :
    Stopped D₀ L R Y a b t w s := by
  obtain ⟨u,e,g,c,z,d⟩ := h
  have p := u.2.same v.2
  refine ⟨v,e.trans (cyl_eq p),?_,c,?_,?_⟩
  · rw [Lookup,← cyl_eq (p.mono c)]; exact g
  · rw [visit,← cyl_eq p]; exact z
  intro i m l
  rw [visit,← cyl_eq (p.mono (.inr m))]
  exact d _ m l

theorem stopped_disjoint {w v t : N M} {r : Real M}
    (h : Stopped D₀ L R Y a b t w r) (g : Stopped D₀ L R Y a b t v r) : w = v := by
  obtain ⟨_,e,_,c,z,d⟩ := h
  obtain ⟨_,f,_,l,u,x⟩ := g
  have p := anti ((total _ _).resolve_right (fun y => d _ y l u))
    ((total _ _).resolve_right (fun y => x _ y c z))
  exact e.trans ((congrArg (Cyl (Y r)) p).trans f.symm)

theorem stopped_weigh (p : Region M L) (D₀ R : Real M → Prop)
    (Y : Real M → Real M) (a b t w : N M) :
    Weigh (Stopped D₀ L R Y a b t w) L R a b := by
  by_cases e : ∃ r, Stopped D₀ L R Y a b t w r
  · obtain ⟨r,h⟩ := e
    have v : Stopped D₀ L R Y a b t w = fibre D₀ Y w :=
      funext fun s => propext ⟨fun z => z.1,stopped_full h⟩
    rw [v]
    have g := h.2.2.2.2.1
    rw [visit,← h.2.1] at g
    exact g
  have z : Stopped D₀ L R Y a b t w = (fun _ => False) :=
    funext fun s => propext (iff_of_false (fun h => e ⟨s,h⟩) id)
  rw [z]; exact weigh_empty p _ _

theorem reaches_stop (p : Region M D₀) (l : Region M L) (q : Region M R)
    (y : SignalD M Y) {r : Real M} {t : N M} (u : D₀ r) (w : Lookup t (Y r) = 1)
    (h : Returns D₀ L R Y a b r) : ∃ v, Stopped D₀ L R Y a b t v r := by
  let i := Num.norm (V.root M)
  obtain ⟨m,⟨c,v⟩,f⟩ := Machine.least
    (P:=fun m => lo t ≤ m ∧ visit D₀ L R Y a b m r)
    (((Num.const _).le i).and (visitD p l q y a b i (RV.const _))) (h _)
  refine ⟨Cyl (Y r) m,⟨u,own _ _⟩,?_⟩
  have e : lo (Cyl (Y r) m) = m := lo_tab _ _
  rw [e]
  exact ⟨rfl,w,c,v,fun i z y g => f i z ⟨y,g⟩⟩

end IU222FO.Decode
