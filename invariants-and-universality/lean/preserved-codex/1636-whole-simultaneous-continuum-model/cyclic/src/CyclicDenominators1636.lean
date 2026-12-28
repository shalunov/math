import CyclicSigned1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Cyclic
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}

theorem freeDP (G : GroupCode V) {f : 𝒳 → V.obj} (d : DF 𝒞 f) :
    DP 𝒞 (fun t => Free (part G (f t))) := by
  unfold Free
  apply IU16410.DP.allG
  apply DP.imp (DP.mem (DG.read (G:=G) (DF.here _)).val d.up)
  apply DP.allN
  apply DP.imp _ (by expo1636)
  apply hullDP _ (by expo1636)
  exact (DP.mem (DG.read (G:=G) (DF.here _)).val d.up.up.up.up).both
    (IU16410.DP.eqG (DG.read (DF.here _)) (DG.read DF.here3)).neg

theorem free_union (h : Line V L) (d : ∀ i, V.mem i L → Free (part G i)) :
    Free (along G L) := by
  intro x b n e
  obtain ⟨i,t,u⟩ := along_iff.mp b
  have w : Definable (fun y => ¬ y=x) := fun a => (IU16410.DP.eqG a (DG.const _ _)).neg
  obtain ⟨j,f,k⟩ := (hull_union h w).mp e
  rcases h.2 _ _ t f with g|g
  · exact d j f x (g _ u) n k
  exact d i t x u n (mono (K':=Without (part G j) x) (fun _ l => ⟨g _ l.1,l.2⟩) _ k)

theorem denominators (g : Abelian G) :
    ∃ I, V.sub I G.carrier ∧ Free (part G I) ∧
      ∀ x : Point G, ∃ n : V.N, 0 < n ∧ Hull (part G I) (power x n) := by
  obtain ⟨I,u,f,w⟩ := internal_maximal (P:=fun i => Free (part G i)) G.carrier
    (freeDP G (DF.input V)) (fun _ h => (V.laws.empty_spec _ h).elim)
    (fun _ l v => free_union l (fun i h => (v i h).2))
  refine ⟨I,u,f,fun x => ?_⟩
  by_contra v
  have a (n : V.N) (b : Hull (part G I) (power x n)) : n=0 :=
    Classical.byContradiction fun z => v ⟨n,N.pos z,b⟩
  obtain ⟨J,j,z⟩ := Definable.code (B':=Insert (part G I) x) (insertD (partD G I) x)
  have h := f.insert g (partD G I) a
  rw [z] at h
  have i : Included (part G I) (part G J) := by rw [←z];exact fun _ b => .inl b
  have c : part G J x := by rw [←z];exact .inr rfl
  exact v ⟨1,zero_lt_one,by rw [first];exact seed (w J j h (below_raw u i) _ c)⟩

def Slice (K : Point G → Prop) (n : V.N) (x : Point G) := K (power x n)

theorem slice_group (g : Abelian G) (b : Group K') (i : V.N) : Group (Slice K' i) := by
  unfold Slice
  refine ⟨fun a => b.1 (internal_power a (DN.const _ i)),by change K' (power 1 i); rw [unit];exact b.one,?_,?_⟩
  · intro x y h k
    rw [prod (g x y)]
    exact b.times h k
  intro x h
  rw [inv]
  exact b.inv h

theorem slice_mono (b : Group K') (i j : V.N) :
    Included (Slice K' i) (Slice K' (i*j)) := by
  intro x h
  unfold Slice
  rw [mul]
  exact b.pow h _

end Cyclic
end Interval
end IU1636.Relative
