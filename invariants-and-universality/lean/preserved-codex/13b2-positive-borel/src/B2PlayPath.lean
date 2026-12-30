import B2PlayClock
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}

theorem playMachine.path (p : playMachine V X a D₀ D₁) (x : V.obj) :
    ∃ U, gamePath V X a D₀ D₁ x U := by
  obtain ⟨P,w⟩ := V.cartesian V.omega X
  obtain ⟨L,m,s⟩ := p.clock w x
  obtain ⟨Y,h,t⟩ := V.iterate m ((w _).mpr ⟨_,_,V.laws.infinity.1.1,p.start,rfl⟩)
  have step (n) (i : V.mem n V.omega) :
      ∃ j b c, V.mem j V.omega ∧ V.mem b X ∧ V.app Y n = V.ordered j b ∧
        V.app Y (V.succ n) = V.ordered (V.succ j) c ∧ turnAt V D₀ D₁ x j b c := by
    obtain ⟨j,b,c,g,l,e,v,d⟩ := s _ (h.2 n i).1
    exact ⟨j,b,c,g,l,e,(V.run_eval m h t _ i).trans v,d⟩
  have good : ∀ n, V.mem n V.omega → ∃ u y, V.atPair Y n u ∧ u = V.ordered n y := by
    refine V.induct (V.env Y) (fun q => ∃ u y, V.atPair (q 1) (q 0) u ∧
      u = V.ordered (q 0) y) (by sets16410) ⟨_,_,t.1,rfl⟩ ?_
    rintro n i ⟨u,y,r,rfl⟩
    obtain ⟨j,b,c,_,_,e,v,_⟩ := step _ i
    have l := (ordered_inj (M := V) ((map_at h r).symm.trans e)).1
    subst j
    exact ⟨_,_,(h.2 _ (V.laws.infinity.1.2 _ i)).2,v⟩
  obtain ⟨_,r⟩ := V.relate V.omega X (V.env Y)
    (fun q => ∃ u, V.atPair (q 2) (q 0) u ∧ u = V.ordered (q 0) (q 1)) (by sets16410)
  obtain ⟨U,v,b⟩ := select r (by
    intro n i
    obtain ⟨u,y,f,rfl⟩ := good _ i
    obtain ⟨j,d,c,_,q,e,_,_⟩ := step n i
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) ((map_at h f).symm.trans e)
    exact ⟨_,q,_,f,rfl⟩)
  have rows (n) (i : V.mem n V.omega) : V.app Y n = V.ordered n (V.app U n) := by
    obtain ⟨u,j,k⟩ := b _ i
    exact (map_at h j).trans k
  refine ⟨U,v,?_,?_⟩
  · have l := (ordered_inj (M := V) ((rows _ V.laws.infinity.1.1).symm.trans (map_at h t.1))).2
    exact l ▸ (v.2 _ V.laws.infinity.1.1).2
  intro n i c d s₁ s₂
  obtain ⟨j,f,z,_,_,l,q,hz⟩ := step _ i
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) ((rows n i).symm.trans l)
  have eq := (ordered_inj (M := V) ((rows _ (V.laws.infinity.1.2 _ i)).symm.trans q)).2
  rw [←map_at v s₁,←map_at v s₂,eq]
  exact hz

end IU13B2.Dyadic.InternalTree.Loom
