import B2CopyRun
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
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}

theorem copyGameRun.read (p : copyGameRun V I J L π Q P G)
    (o : V.Map π (V.app L V.empty) Q) (k : V.mem i V.omega)
    (h : atStage V I J L π (V.app P i) u y) :
    V.app (V.app G i) u = y := by
  obtain ⟨d,x,l,a,e,m⟩ := h
  have q := (p.start o l).trans (map_at o a)
  rcases V.omega_ord.2.2 _ _ V.laws.infinity.1.1 k with rfl|w|w
  · rw [e p.base]
    exact q
  · have v := p.legal _ _ k w
    rw [p.base] at v
    obtain ⟨f,r,z⟩ := m v
    have c := p.commute _ _ k w f x u
    rw [p.base] at c
    exact (c r z l d).symm.trans q
  exact (V.laws.empty_spec _ w).elim

def copyValue (V : ZFCModel.{0}) (P G W k : V.obj) :=
  V.app (V.app G k) (V.app W (V.app P k))

theorem copyGameRun.values (p : copyGameRun V I J L π Q P G)
    (m : V.Map W V.omega A) (d : ∀ i, V.mem i V.omega → V.mem (V.app W i) (V.app L i))
    (X : V.obj) :
    ∃ Y, ∀ y, V.mem y Y ↔ ∃ k, V.mem k V.omega ∧ V.mem (V.app P k) X ∧
      copyValue V P G W k = y := by
  obtain ⟨_,g⟩ := p.graph
  obtain ⟨Y,h⟩ := V.cut Q (push V.omega (push P (push G (push W (V.env X)))))
    (fun s => ∃ k i σ w, V.mem k (s 1) ∧ V.atPair (s 2) k i ∧ V.atPair (s 3) k σ ∧
      V.atPair (s 4) i w ∧ V.mem i (s 5) ∧ V.atPair σ w (s 0)) (by sets16410)
  refine ⟨Y,fun y => (h y).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,k,i,σ,w,l,b,c,u,j,v⟩
    obtain rfl := (map_at p.path b).symm
    obtain rfl := (map_at g c).symm
    obtain rfl := (map_at m u).symm
    exact ⟨k,l,j,map_at (p.atomic _ l).1.map v⟩
  rintro ⟨k,l,j,rfl⟩
  have i := p.path.2 k l
  have b := (p.atomic _ l).1.map.2 _ (d _ i.1)
  exact ⟨b.1,k,_,_,_,l,i.2,(g.2 _ l).2,(m.2 _ i.1).2,j,b.2⟩


end IU13B2.Dyadic.InternalTree.Loom
