import LockedGuess1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}

/-- Bounding the next-point function in the prior quotient suffices.
The chain condition here is at most aleph-one per antichain. -/
theorem chain_guess (c : Coded V P) (g : Generic P G) (h : o ∈ G)
    (z : (carrier c g o).ZFC) (cc : Chain P V.omegaOne) (w : Guesses V D) :
    Guesses (model c g o z) (inc g o D) := by
  refine ⟨bound_inc c g h w.size,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (inc_members g h _ _).mp hx
    exact inc_ladder c g h z (w.shape _ hi)
  intro F m
  obtain ⟨R,u,b⟩ := graph_cover (A:=V.omegaTwo) (B:=V.omegaTwo) c g h cc m
  obtain ⟨S,s⟩ := V.defineRel V.omegaTwo V.omegaTwo
    (fun x j => ∀ y, V.mem y V.omegaTwo → V.atPair R x y → V.mem y j) (by cells1634)
  obtain ⟨f,fm,k⟩ := select s (by
    intro x hx
    obtain ⟨C,e⟩ := V.defineSet V.omegaTwo (V.atPair R x) (by cells1634)
    obtain ⟨j,hj,t⟩ := regular (inf_one V) V.laws.omegaTwo_spec
      (fun _ h => ((e _).mp h).1) (b _ hx _ e)
    exact ⟨_,hj,fun y hy p => t _ ((e _).mpr ⟨hy,p⟩)⟩)
  obtain ⟨L,l,a⟩ := w.guesses _ fm
  have t := w.shape _ l
  refine ⟨inc g o L,(inc_mem c g h _ _).mpr l,closes_of_entries c g h z t m ?_⟩
  intro i hi x y hx hy fxy
  have hb := ev_mem t.1.1 hi
  have r := (inf_two V).1.1.1 _ hb _ hx
  have j := a _ hi _ hx
  rw [ev_map fm r] at j
  exact (inf_two V).1.1.2.1 _ hb _ j _ (k _ r _ hy (u _ _ r hy fxy))

theorem ccc_guess (c : Coded V P) (g : Generic P G) (h : o ∈ G)
    (z : (carrier c g o).ZFC) (cc : Chain P V.omega) (w : Guesses V D) :
    Guesses (model c g o z) (inc g o D) :=
  chain_guess c g h z (fun X k => IU16410.ZFCModel.trans (cc X k)
    (sub_bound (inf_sub (inf_one V)))) w

end IU1636.Relative
