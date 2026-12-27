import IU222PosteriorCrossing
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y : Real M → Real M} {T : N M → Real M → Prop}

def Crosses (P : Real M → Prop) (X Y : Real M → Real M) (T : N M → Real M → Prop)
    (z : N M) (r : Real M) :=
  let i := lo (lo z)
  let w := hi (lo z)
  let a := lo (lo (hi z))
  let b := hi (lo (hi z))
  let c := lo (hi (hi z))
  let d := hi (hi (hi z))
  weighted a d < weighted b c ∧ History P X w r ∧ Recurrent P X Y (T i) w c d r ∧
    ¬Persistent P X Y (T i) w a b r

theorem crossesD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (t : ChoiceDef M T) :
    ChoiceDef M (Crosses P X Y T) := by
  intro Γ A z r u v
  let i := u.lo.lo
  let w := u.lo.hi
  let a := u.hi.lo.lo
  let b := u.hi.lo.hi
  let c := u.hi.hi.lo
  let d := u.hi.hi.hi
  let j := (Num.norm (V.last A)).up
  let l := Num.norm (V.last A.up)
  exact ((weightedD a d).lt (weightedD b c)).and ((histD p x w v).and
    ((D.allN (D.exN ((j.le l).and
      (forecastAtD p x y t i.up.up w.up.up l c.up.up d.up.up (y v).up.up)))).and
    (D.exN (D.allN ((j.le l).imp
      (forecastAtD p x y t i.up.up w.up.up l a.up.up b.up.up (y v).up.up)))).neg))

def Settles (P : Real M → Prop) (X Y : Real M → Real M) (T : N M → Real M → Prop)
    (r : Real M) :=
  ∀ i w a b c d, History P X w r → weighted a d < weighted b c →
    Recurrent P X Y (T i) w c d r → Persistent P X Y (T i) w a b r

/-- One conull set for all coded tests, histories and separated cuts. -/
theorem settles_ae (ad : AD M) (p : Region M P) (x : SignalD M X)
    (y : SignalD M Y) (t : ChoiceDef M T) : AE M (Settles P X Y T) := by
  let B := Crosses P X Y T
  have u : Region M (fun r => ∀ z, ¬B z r) := by
    intro Γ A r v
    exact D.allN (crossesD p x y t (Num.norm (V.last _)) v.up).neg
  have n (z : N M) : Vanishes (B z) := by
    intro k
    by_cases e : weighted (lo (lo (hi z))) (hi (hi (hi z))) <
        weighted (hi (lo (hi z))) (lo (hi (hi z)))
    · exact (no_crossing ad p x y (T:=T (lo (lo z))) (fun r => t (Num.const _) r)
        (hi (lo z)) e k).sub fun _ h => h.2
    exact (no_crossing ad p x y (T:=T 0) (fun r => t (Num.const _) r)
      0 (a:=0) (d:=1) (b:=1) (c:=1) (by rw [wt_zero,wt_one]; exact next 0)
      k).sub fun _ h => (e h.1).elim
  have l : AE M (fun r => ∀ z, ¬B z r) := by
    apply (raw_law ad u).mpr
    intro k
    apply (thin_sum ad (crossesD p x y t) (k:=k) (fun z => n z _)).sub
    intro r h
    obtain ⟨z,e⟩ := not_forall.mp h
    exact ⟨z,not_not.mp e⟩
  apply l.imp
  intro r v i w a b c d g e f
  apply byContradiction
  intro h
  apply v (cp (cp i w) (cp (cp a b) (cp c d)))
  simp only [B,Crosses,lo_cp,hi_cp]
  exact ⟨e,g,f,h⟩

theorem between_ratios {a b c d : N M} (z : weighted a d < weighted b c) :
    weighted a (plus b d) < weighted b (plus a c) ∧
    weighted (plus a c) d < weighted (plus b d) c := by
  constructor
  · rw [wt_add,wt_add,wt_comm a b]
    exact strictR _ z
  rw [wt_comm _ d,wt_comm _ c,wt_add,wt_add,wt_comm d a,wt_comm c b,wt_comm d c]
  rw [IU823FO.comm (weighted a d),IU823FO.comm (weighted b c)]
  exact strictR _ z

/-- The Borel lower-limit readout is also the strict upper-limit cut
on the same sample, with the same history. -/
theorem limit_readout {r : Real M} (s : Settles P X Y T r)
    (i w a b : N M) (h : History P X w r) :
    EventuallyAbove P X Y T i w a b (Y r) ↔
    ∃ c d, weighted a d < weighted b c ∧ Recurrent P X Y (T i) w c d r := by
  constructor
  · rintro ⟨c,d,m,l,e⟩
    exact ⟨c,d,l,fun j => ⟨plus j m,leP j m,e _ (by rw [IU823FO.comm]; exact leP _ _)⟩⟩
  rintro ⟨c,d,l,e⟩
  obtain ⟨u,v⟩ := between_ratios l
  obtain ⟨m,z⟩ := s _ _ _ _ _ _ h v e
  exact ⟨_,_,m,u,z⟩

end IU222FO.Decode
