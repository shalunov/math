import RR.ModelJointRecovery
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4400000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}


open Listing Listing.Lottery Listing.Lottery.Shift Listing.Lottery.Shift.Energy

namespace Assembly
open Consumer Chart Reading

/-- The actual law, actual joint observation and the single pair of programs
all use the same exception and selected representative. -/
def Recovered (b W L E : Real M) (g : Real M → Real M) :=
  ∃ (J : Bi M) (T : Op M), BiD J ∧
    (∀ i, bit (parameter J) i = 1 ↔ High J (lo i) (sample (hi i)) (lo (hi i))) ∧
    ¬Thin (fun x => ¬AllOpen E x ∧ Listing.run T (visible g x) = parameter J ∧
      Listing.run (decode M) (join (parameter J) (Listing.graph x)) = visible g x)
      (eighth M) ∧
    Represented b W L (parameter J) E g

theorem recover_run (ad : AD M) {base W L E : Real M} {g : Real M → Real M}
    (w : Field (fun x => (g x).v)) (run : CatalogRun base W L E g) {b d e : N M}
    (hb : ninth M ≤ b) (hd : primaryWidth b ≤ d) (he : auxiliaryWidth b d ≤ e) :
    Recovered base W L E g := by
  obtain ⟨c,_⟩ := coins_at d
  obtain ⟨U,p,r,z,h,a,v,_,j,_,y,m,_,sim,l,x⟩ := run d e b (ninth_width _ hb) hd he c
  obtain ⟨T,o⟩ := read_joint ad w hb hd he z c p r j sim
  have rev := reverse ad a.1 (visible_map w) (high_margins y (trigger_iff j))
  refine ⟨_,T,j,m,shared_domain (cheaper l (ll (.inr (next _)) (ninth_width _ hb)))
    (fun x u => h x (v x u)) o rev,x.resolve_left ?_⟩
  intro bad
  exact bad (o.sub fun _ t => ⟨t.1,fun w => t.2 ⟨T,w⟩⟩)

def RecoveredFailure (F : Real M → M.obj) (b : Real M) :=
  ∀ W : Real M, ∃ L : Real M, OpenMass.Catalog W L ∧
    let B := law b L
    let q := reader M
    let a := name B q
    ∃ (g : Real M → Real M) (C E : Real M), Field (fun x => (g x).v) ∧
      (∀ x, Reads C x (g x)) ∧ Small E ∧
      (∀ x, ¬AllOpen E x → TLe b (a x) ∧ TLe x (a x) ∧ F (a x) = degree (g x) ∧
        TLe (a x) (g x) ∧ ¬TLe (g x) (a x) ∧ ∀ r, TLe r (g x) → ¬MartinLof (a x) r) ∧
      (∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree x = degree y →
        degree (g x) = degree (g y)) ∧ Recovered b W L E g

theorem recovered_of_not_AD (p : ¬ ADTheorem.{u}) :
    ∃ M : Model.{u}, AD M ∧ DC M ∧ ∃ F : Real M → M.obj, DegreeMap F ∧
      OnCone (Raises F) ∧ ∃ b, RecoveredFailure F b := by
  obtain ⟨M,a,d,F,f,h,b,z⟩ := catalog_of_not_AD p
  refine ⟨M,a,d,F,f,h,b,fun W => ?_⟩
  obtain ⟨L,v,g,C,E,j,k,l,t,r,w⟩ := z W
  exact ⟨L,v,g,C,E,j,k,l,t,r,recover_run a j w (refl _) (refl _) (refl _)⟩
end Assembly

end RR.Internal
