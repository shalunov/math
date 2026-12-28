import IU1712Transport
/-! Send a graph on an arbitrary internal small domain to the roster and add isolates. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2700000
noncomputable section
universe u
namespace IU1712.Join
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code
variable {N L X Y Z D H K I E F T x y z a b : ZFSet.{u}} {m : Arrow}

variable (U : Space N) (B : FiniteFrame N)

include U B in
theorem pushLegal (hX : X ∈ N) (hl : L ∈ N) (he : E ∈ N) (d : Legal m N omega L X D)
    (e : Injects X L E) (shape : Shape L H) (p : PushEdges X D E H) :
    Legal m N omega L L H := by
  have v := pushMap U B .valency hX hl he d.1 e p
  refine ⟨shape,?_,?_⟩
  · intro i hi
    by_cases assigned : ∃ x ∈ X, pair x i ∈ E
    · obtain ⟨x,hx,xi⟩ := assigned
      obtain ⟨a,ha,F,hf,f,k⟩ := d.2.1 _ hx
      obtain ⟨R,hr,r,q⟩ := (v.2.2 _ hx _ hi xi).1
      obtain ⟨T,ht,t,w⟩ := composite U hl hX (U.down hl ha) hr hf r f
      refine ⟨a,ha,T,ht,t,?_⟩
      intro j hj ij
      obtain ⟨y,hy,xy,jy⟩ := q j hj ij
      obtain ⟨u,hu,yu⟩ := k y hy xy
      exact ⟨_,hu,(w _ _).mpr ⟨hj,hu,y,hy,jy,yu⟩⟩
    · refine ⟨i,hi,∅,B.empty,fun _ _ _ _ _ _ _ _ h => (notMem_empty _ h).elim,?_⟩
      intro j _ ij
      obtain ⟨x,hx,_,_,xi,_⟩ := (p _ _).mp ij
      exact (assigned ⟨x,hx,xi⟩).elim
  cases m with
  | ordinary | valency => rfl
  | forest =>
    intro A ha _ fin ne
    by_cases all : ∀ i ∈ A, ∃ x ∈ X, pair x i ∈ E
    · have hv := two ha he
      obtain ⟨T,ht,t⟩ := select U hX hv (Test.someIn U (parameter hv 0)
        (Test.edge U input.up Slot.new (parameter hv 1).up))
      have sub' : ∀ z ∈ T, z ∈ X := fun z hz => ((t z).mp hz).1
      have hit (i : ZFSet.{u}) (hi : i ∈ A) : ∃ x ∈ T, pair x i ∈ E := by
        obtain ⟨x,hx,xi⟩ := all i hi
        exact ⟨x,(t x).mpr ⟨hx,i,hi,xi⟩,xi⟩
      obtain ⟨i,hi,_⟩ := ne
      obtain ⟨x,hx,_⟩ := hit _ hi
      obtain ⟨n,hn,k⟩ := fin
      obtain ⟨j,rfl⟩ := omega_cases hn
      have small : Into N T A := ⟨_,he,matchingOf e,fun z hz => ((t z).mp hz).2⟩
      have f := chain U ht ha (B.nat j) (toBelow U ht ha small) (toBelow U ha (B.nat j) k)
      obtain ⟨z,hz,leaf⟩ := d.2.2 T ht sub' ⟨_,von_mem j,toInto f⟩ ⟨x,hx,rfl⟩
      obtain ⟨_,a,aa,za⟩ := (t _).mp hz
      refine ⟨a,aa,?_⟩
      intro b hb c hc ab ac
      obtain ⟨s,hs,sb⟩ := hit _ hb
      obtain ⟨w,hw,wc⟩ := hit _ hc
      have eq := leaf s hs w hw ((liftEdge e p za sb).mpr ab) ((liftEdge e p za wc).mpr ac)
      exact (e.1.2 _ (sub' _ hw)).unique (eq ▸ sb) wc
    · push Not at all
      obtain ⟨i,hi,no⟩ := all
      refine ⟨i,hi,?_⟩
      intro j _ _ _ ij
      obtain ⟨x,hx,_,_,xi,_⟩ := (p _ _).mp ij
      exact (no x hx xi).elim

include U B in
theorem normalize (hl : L ∈ N) (hX : X ∈ N) (hd : D ∈ N)
    (g : Guest N (kind m) L X D) :
    ∃ H ∈ N, Legal m N omega L L H ∧ ∃ E ∈ N, MapTest m N omega X D L H E := by
  obtain ⟨d,E,he,e⟩ := (legalIff U B _ hl hX hd).mp g
  obtain ⟨H,hh,s,p⟩ := pushExists U hX hl hd he d.1 e
  exact ⟨H,hh,pushLegal U B hX hl he d e s p,E,he,pushMap U B m hX hl he d.1 e p⟩

include U B in
theorem full (hl : L ∈ N) (hd : D ∈ N) (g : Legal m N omega L L D) :
    Guest N (kind m) L L D :=
  (legalIff U B m hl hl hd).mpr ⟨g,subBelow (diagonal U hl) (fun _ h => h)⟩

end IU1712.Join
end
