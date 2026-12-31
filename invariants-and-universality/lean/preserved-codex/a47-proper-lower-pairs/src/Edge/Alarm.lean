import Edge.Fresh
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {F H : Real M → Prop}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

open Directed Directed.Design
variable {J : Real M → M.obj} {O : Real M} {d : Directed.Design M} {α : Fn M}

def converted (d : Directed.Design M) (B R Z : Real M) :=
  let s := d.seed B R Z
  LeastPredecessor.Internal.Runs d.bits R s.label ∧
  LeastPredecessor.Internal.Runs d.bits Z s.chart ∧
  LeastPredecessor.Internal.Runs d.main s.tuple (d.right s) ∧ d.root s = R

/-- Same witness formula as Directed.Design.Alarm. Neither the larger
observation import nor the later conditional-law module is needed. -/
def alarm (d : Directed.Design M) (P X W : Real M) (s : Directed.Seed M) :=
  ∃ n b, (b = 0 ∨ b = 1) ∧ Directed.ask s n ≠ b ∧
    ∃ h, TLe h (join P (d.root s)) ∧ Sample P (d.sampler (cp n b)) h ∧
    ∃ a c, ¬AE (fun E => ¬Trial (Difference (d.prime (cp n b)) h) X W a c E)

def raised (d : Directed.Design M) (O B P R : Real M) (i j : N M) (Z : Real M) :=
  let s := d.seed B R Z
  alarm d P (join O (leftAt s i)) (join O (d.rightAt s j)) s

def clearRow (d : Directed.Design M) (O B P R : Real M) (i j n b e l m : N M) (Z : Real M) :=
  let s := d.seed B R Z
  let H := Program.readout (join P R) e
  converted d B R Z → (b = 0 ∨ b = 1) → Directed.ask s n ≠ b →
    atom e P H R → Sample P (d.sampler (cp n b)) H →
    AE (fun E => ¬Trial (Difference (d.prime (cp n b)) H)
      (join O (leftAt s i)) (join O (d.rightAt s j)) l m E)

def samplers (d : Directed.Design M) (P : Real M) :=
  Inside d.prime ∧ Inside d.sampler ∧ ∀ n b, b = 0 ∨ b = 1 →
    ∃ α, Computes (bit P) α ∧ diffuse (d.sampler (cp n b)) α

theorem fixed_row (ad : AD M) (h : High J P C) (p : TLe C O) (g : TLe B O)
    (r : Root J P O R) (s : samplers d P) (i j n b e l m : N M) :
    AE (clearRow d O B P R i j n b e l m) ∨ obstruction d O B P i j := by
  by_cases w : b = 0 ∨ b = 1
  · obtain ⟨α,u,a⟩ := s.2.2 n b w
    let H := Program.readout (join P R) e
    by_cases f : Sample P (d.sampler (cp n b)) H
    · obtain ⟨k,x⟩ := sample_clean e a u f
      rcases actual_or_fresh ad h p g r w a u i j e k l m with v|v
      · left
        apply v.mono
        intro Z v z _ q t _
        apply v.mono
        rintro E y ⟨U,V,c,b,g⟩
        exact y ⟨_,z.1,_,z.2.1,_,z.2.2.1,H,t,U,c,V,b,q,x,g⟩
      exact .inr v
    exact .inl (certain fun _ _ _ _ _ v => (f v).elim)
  exact .inl (certain fun _ _ u => (w u).elim)

theorem sampleD₀ (P : Real M) (i : Num A p) (a : RV A x) :
    D A (fun z => Sample P (p z) (x z)) := by
  apply D.exR
  let y := RV.view (IU823FO.V.last A)
  exact (mlD (RV.const _) y).and (Program.implementsD y i.up a.up)

theorem trialFairD {v : Γ → Real M} {c₀ : Γ → N M}
    (a : RV A x) (b : RV A y) (g : RV A v) (s : Num A c₀) (u : Num A p) (t : Num A q) :
    D A (fun z => AE (fun E => ¬Trial (Difference (c₀ z) (v z)) (x z) (y z) (p z) (q z) E)) := by
  apply aeD (P:=fun z E => ¬ Trial (Difference (c₀ z) (v z)) (x z) (y z) (p z) (q z) E)
  apply D.neg
  apply D.exR
  apply D.exR
  let z := (RV.view (IU823FO.V.last A.up.up)).up.up
  let U := (RV.view (IU823FO.V.last A.up.up.up)).up
  let V := RV.view (IU823FO.V.last A.up.up.up.up)
  exact (Program.implementsD (a.up.up.up.up.up.join z) u.up.up.up.up.up U).and
    ((Program.implementsD (b.up.up.up.up.up.join z) t.up.up.up.up.up V).and
      (differenceD s.up.up.up.up.up g.up.up.up.up.up U V))

theorem convertD (d : Directed.Design M) (B R : Real M) (v : RV A x) :
    D A (fun z => converted d B R (x z)) := by
  let y := RV.const (A:=A) R
  let l := Program.readoutD y (Num.const d.bits)
  let c := Program.readoutD v (Num.const d.bits)
  let t := (RV.const B).join (l.join c)
  exact (Program.implementsD y (Num.const _) l).and
    ((Program.implementsD v (Num.const _) c).and
      ((Program.implementsD t (Num.const _) (Program.readoutD t (Num.const _))).and
      (((Program.readoutD l (Num.const d.unroll)).eq y).congr (fun _ => ⟨Real.ext,fun r => congrArg Real.v r⟩))))

theorem rowD₀ (s : samplers d P) (O B R : Real M) {i j : Γ → N M} (i₀ : Num A i) (j₀ : Num A j)
    {e l m : Γ → N M} (a : Num A p) (b : Num A q) (u : Num A e)
    (f : Num A l) (v : Num A m) (z : RV A x) :
    D A (fun t => clearRow d O B P R (i t) (j t) (p t) (q t) (e t) (l t) (m t) (x t)) := by
  let y := RV.const (A:=A) R
  let L := Program.readoutD y (Num.const d.bits)
  let c := Program.readoutD z (Num.const d.bits)
  let base := RV.const (A:=A) B
  let t := base.join (L.join c)
  let w := Program.readoutD t (Num.const d.main)
  let H := Program.readoutD (RV.const (join P R)) u
  let guess := Num.cond (a.lo.le a) (bitD t a.lo) (bitD base (Num.const 0))
  apply (convertD d B R z).imp
  apply ((b.eq (Num.const 0)).or (b.eq (Num.const 1))).imp
  apply (guess.eq b).neg.imp
  apply (Program.implementsD (RV.const (join P R)) u H).imp
  apply (sampleD₀ P ((FnV.fixed s.2.1).call (a.cp b)) H).imp
  exact trialFairD ((RV.const O).join (base.join (permD L c i₀)))
    ((RV.const O).join (base.join (permD L w j₀))) H
    ((FnV.fixed s.1).call (a.cp b)) f v

end Edge
