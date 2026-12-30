import FirstJump.Internal.Estimates.Weights

/-! Density bounds are on the actual preimages of model cylinders.
Finite representatives need agree with the transformed tape only
on the retained cells, modulo a null set. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
variable {R B : N M} {cr : Coins R} {cm : Coins B}
  {T Z : Real M → Real M} {D : Real M → Prop}
  {v : Real M → N M} {q : Selector M} {a : Dyad M}

def Marginal (T : Real M → Real M) (a : Dyad M) :=
  ∀ m y, Ceiling (fun r => Cyl (T r) m = Cyl y m) ⟨a.num,plus m a.exp⟩

def Joint (T Z : Real M → Real M) (a : Dyad M) :=
  ∀ m k y u, Ceiling (fun r => Cyl (T r) m = Cyl y m ∧ Cyl (Z r) k = Cyl u k)
    ⟨a.num,plus k (plus m a.exp)⟩

structure Decoder (cr : Coins R) (cm : Coins B) (T : Real M → Real M)
    (D : Real M → Prop) (v : Real M → N M) : Prop where
  region : Region M D
  localD : Local cr.width D
  measured : Measured v
  window : Window cr.width v
  range : ∀ r, D r → v r < B
  accurate : NullSet (fun r => D r ∧ v r ≠ Grid.digit cm (T r))

def fiber (P : Real M → Prop) (v : Real M → N M) (i : N M) (r : Real M) :=
  P r ∧ v r = i

theorem fiber_realize {P : Real M → Prop} (p : Region M P)
    (l : Local cr.width P) (b : Measured v) (w : Window cr.width v) (i : N M) :
    countAt R (fun j => P (point cr j)) (fun j => v (point cr j)) i =
      size (fiber P v i) cr.width := by
  have d : Region M (fiber P v i) := fun x => (p x).and ((b x).eq (Num.const _))
  have e : Local cr.width (fiber P v i) := fun x y h g => ⟨l x y h g.1,(w x y h).symm.trans g.2⟩
  rw [←ind_mass cr d e]
  apply congrArg (sigma R)
  funext j
  by_cases t : fiber P v i (point cr j)
  · exact (ite_eq_left (show P (point cr j) ∧ v (point cr j) = i from t)).trans
      (ite_eq_left t).symm
  exact (ite_eq_right (show ¬(P (point cr j) ∧ v (point cr j) = i) from t)).trans
    (ite_eq_right t).symm

def retain (D : Real M → Prop) (q : Selector M) (u r : Real M) :=
  D r ∧ q.Hit r u

theorem Decoder.keep (h : Decoder cr cm T D v) (l : q.l ≤ cr.width) (u : Real M) :
    Decoder cr cm T (retain D q u) v where
  region := fun x => (h.region x).and (q.hitD x (RV.const _))
  localD := fun _ _ g t =>
    ⟨h.localD _ _ g t.1,(Selector.respects (g.mono l)).symm.trans t.2⟩
  measured := h.measured
  window := h.window
  range := fun _ g => h.range _ g.1
  accurate := fun k => (h.accurate k).sub fun _ t => ⟨t.1.1,t.2⟩

theorem Decoder.regionF (h : Decoder cr cm T D v) (i : N M) : Region M (fiber D v i) :=
  fun x => (h.region x).and ((h.measured x).eq (Num.const _))

theorem Decoder.localF (h : Decoder cr cm T D v) (i : N M) : Local cr.width (fiber D v i) :=
  fun x y g t => ⟨h.localD _ _ g t.1,(h.window x y g).symm.trans t.2⟩

theorem Decoder.marginal (h : Decoder cr cm T D v) (law : Marginal T a)
    (i : N M) (t : i < B) :
    stretch (size (fiber D v i) cr.width) (plus cm.width a.exp) ≤ stretch a.num cr.width := by
  apply cap_ae (h.regionF i) (h.localF i) (law cm.width (point cm i))
  intro k
  refine (h.accurate k).sub ?_
  rintro r ⟨⟨e,z⟩,f⟩
  refine ⟨e,fun p => f (cyl_eq (a:=T r) (b:=point cm i) ?_)⟩
  have u := (Grid.draw_design (d:=cm) t (T r)).mp (p.symm.trans z)
  exact fun j l => (u j l).symm

theorem Decoder.joint (h : Decoder cr cm T D v) (law : Joint T Z a)
    (l : q.l ≤ cr.width) (matchZ : q.Matches Z) (u : Real M) (i : N M) (t : i < B) :
    stretch (size (fiber (retain D q u) v i) cr.width) (plus q.k (plus cm.width a.exp)) ≤
      stretch a.num cr.width := by
  have g := h.keep l u
  apply cap_ae (g.regionF i) (g.localF i) (law cm.width q.k (point cm i) u)
  intro k
  refine ((h.accurate (S k)).either (matchZ (S k))).sub ?_
  rintro r ⟨⟨⟨e,y⟩,z⟩,f⟩
  by_cases p : v r = Grid.digit cm (T r)
  · have s := (Grid.draw_design (d:=cm) t (T r)).mp (p.symm.trans z)
    exact .inr ⟨⟨u,y⟩,fun j => f ⟨cyl_eq (a:=T r) (b:=point cm i)
      (fun j m => (s j m).symm), j.symm.trans y⟩⟩
  exact .inl ⟨e,p⟩

end FirstJump.Internal.Estimates
