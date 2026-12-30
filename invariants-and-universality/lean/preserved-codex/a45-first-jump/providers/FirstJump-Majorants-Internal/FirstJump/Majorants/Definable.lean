import FirstJump.Majorants.Weak
import FirstJump.Majorants.Fubini
/-! Object-level representation of the closed family and the representative.
Neither object requires an external choice of an enumeration in M. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal Computes Consumer Chart Rounding Energy Cubical
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {X Y : Γ → Real M}
variable {m n x y z w a c h d l r s t p q : N M} {E b U Z α β : Real M} {f g : Fn M}

variable {G : Γ → Fn M} {lev : Fn M} {I J K L : Γ → N M}

theorem bracketsD (v : FnV A G) : D A (fun z => Brackets (G z)) := by
  have t : D A (fun z => (∀ i p, hi (G z (cp i p)) ≤ S (lo (G z (cp i p)))) ∧
      ∀ i p q, stretch (lo (G z (cp i p))) q ≤ stretch (hi (G z (cp i q))) p) := by
    let i := (Num.norm (V.last A)).up
    let p := Num.norm (V.last A.up)
    let q := Num.norm (V.last A.up.up)
    let y := v.up.up.call (i.cp p)
    let w := v.up.up.up.call (i.up.cp q)
    exact (D.allN (D.allN (y.hi.le y.lo.s))).and
      (D.allN (D.allN (D.allN ((stretchD y.lo.up q).le (stretchD w.hi p.up)))))
  exact t.congr (fun z =>
    ⟨fun w => ⟨v.internal z,w.1,w.2⟩,fun r => ⟨r.narrow,r.coherent⟩⟩)

theorem cubeD (v : FnV A G) : D A (fun z => Cube (G z)) := by
  let i := (Num.norm (V.last A)).up
  let p := Num.norm (V.last A.up)
  exact D.allN (D.allN ((v.up.up.call (i.cp p)).lo.le (stretchD (Num.const _) p)))

theorem sumLeD (v : FnV A G) (i : Num A I) (j : Num A J) (k : Num A K) (l : Num A L) :
    D A (fun z => SumLe (G z) (I z) (J z) (K z) (L z)) := by
  let p := Num.norm (V.last A)
  let x := v.up.call (i.up.cp p)
  let y := v.up.call (j.up.cp p)
  let a := v.up.call (k.up.cp p)
  let b := v.up.call (l.up.cp p)
  exact D.allN ((x.lo.add y.lo).le (a.hi.add b.hi))

theorem coherentD (v : FnV A G) : D A (fun z => Coherent (G z)) := by
  apply D.allN
  apply D.allR
  apply D.allR
  apply D.allR
  apply D.allN
  let h := (Num.norm (V.last A)).up.up.up.up
  let a := (RV.view (V.last A.up)).up.up.up
  let x := (RV.view (V.last A.up.up)).up.up
  let y := (RV.view (V.last A.up.up.up)).up
  let m := Num.norm (V.last A.up.up.up.up)
  apply D.imp (agreeD a x m)
  apply D.imp (agreeD a y m)
  apply D.imp ((bitD x m).eq (Num.const _))
  apply D.imp ((bitD y m).eq (Num.const _))
  let i := h.cp (cylD a m)
  let j := h.cp (cylD x m.s)
  let k := h.cp (cylD y m.s)
  let w := v.up.up.up.up.up
  exact (sumLeD w i i j k).and (sumLeD w j k i i)

theorem rootD (e : Inside lev) (v : FnV A G) :
    D A (fun z => ∀ h, Upper (G z) (slot h (Listing.blank M) 0) 1 (lev h)) := by
  let h := (Num.norm (V.last A)).up
  let p := Num.norm (V.last A.up)
  let i := h.cp (Num.const (Cyl (Listing.blank M) 0))
  exact D.allN (D.allN ((stretchD (v.up.up.call (i.cp p)).lo
    ((FnV.fixed e).call h)).le (stretchD (Num.const _) p)))

theorem dominatesD (E : Real M) (u : RV A X) (v : FnV A G) :
    D A (fun z => ∀ h (a : Real M) m n, ev m ≤ n →
      Lower (G z) (slot h a m) (mass E (X z) (Chart.record (G z)) h n a m) n) := by
  apply D.allN
  apply D.allR
  apply D.allN
  apply D.allN
  let h := (Num.norm (V.last A)).up.up.up
  let a := (RV.view (V.last A.up)).up.up
  let m := (Num.norm (V.last A.up.up)).up
  let n := Num.norm (V.last A.up.up.up)
  apply D.imp ((m.add m).le n)
  let p := Num.norm (V.last A.up.up.up.up)
  let i := h.cp (cylD a m)
  let w := v.up.up.up.up
  let x := massD E u.up.up.up.up (chartD w) h n a m
  exact D.allN ((stretchD x.up p).le (stretchD (w.up.call (i.up.cp p)).hi n.up))

theorem familyD (E : Real M) (e : Inside lev) (u : RV A X) (v : FnV A G) :
    D A (fun z => Family E lev (X z) (G z)) :=
  ((bracketsD v).and ((cubeD v).and ((coherentD v).and
    ((rootD e v).and (dominatesD E u v))))).congr (fun _ =>
      ⟨fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩,
       fun p => ⟨p.valid,p.cube,p.coherent,p.root,p.dominates⟩⟩)

def Member (E : Real M) (lev : Fn M) (x : Real M) :=
  ∃ w : M.obj, Family E lev (pairPart x) (val M w) ∧
    (Chart.record (val M w)).v = (seedPart x).v

theorem memberR (E : Real M) (e : Inside lev) : Region M (Member E lev) := by
  intro Γ A X x
  let f := FnV.rd (V.last A)
  exact D.ex ((familyD E e (pairD x.up) f).and ((chartD f).v.eq (seedD x.up).v))

def Presents (L : M.obj) (E : Real M) (lev : Fn M) :=
  ∀ b g, Brackets g → Cube g →
    (M.mem (join b (Chart.record g)).v L ↔ Family E lev b g)

theorem represents (E : Real M) (e : Inside lev) : ∃ L, Presents L E lev := by
  obtain ⟨L,w⟩ := sep (M.power M.omega) (memberR E e (RV.view (V.root M)))
  refine ⟨L,fun b g v u => ?_⟩
  rw [w,view_eq,Member,pair_join,seed_join]
  constructor
  · rintro ⟨_,y,t,d⟩
    apply family_closed E lev b g v u
    exact fun l => ⟨b,_,t,fun _ _ => rfl,fun i _ => by unfold bit; rw [d];exact id⟩
  intro h
  obtain ⟨y,a⟩ := v.inside.repr
  exact ⟨(M.power_spec _ _).mpr (join b (Chart.record g)).sub,y,by rw [← a];exact ⟨h,rfl⟩⟩

theorem limit_field (v : Inside g) :
    Field (fun x => (Chart.record (limit g x)).v) := by
  obtain ⟨G,w⟩ := replace (M.power M.omega)
    ((V.root M).ord (chartD (limitD (FnV.fixed v) (RV.view (V.root M)))).v)
  refine ⟨G,fun z => (w _).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,m,rfl⟩
    let r : Real M := ⟨a,(M.power_spec _ _).mp m⟩
    exact ⟨r,by change M.ordered r.v (Chart.record (limit g (view M r.v))).v = _;rw [view_eq]⟩
  rintro ⟨X,rfl⟩
  exact ⟨X.v,(M.power_spec _ _).mpr X.sub,by rw [view_eq]⟩

end FirstJump.Majorants.Internal
