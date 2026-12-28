import IntervalRecords1636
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
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}

theorem record_subset (g : Guesses V D) (j : Tags V D J) (n : Horn V (π₀ V t))
    (b : V.mem (arg V t) D) (u : V.sub S V.omegaOne)
    (w : Record V D J S t) (v : Record V D J T t) : V.sub S T := by
  intro i hi
  by_contra no
  obtain ⟨F,A,q,p,l,k⟩ := w
  obtain ⟨E,B,r,s,h,y⟩ := v
  have a := u _ hi
  exact separation n (g.shape _ b) (ev_mem j.1 b) (j.2.2 _ b) s p
    (h.trans l.symm) y k a (fun _ e z => no ((r _ b _ a _ e).mp z))
    (fun _ e => (q _ b _ a _ e).mpr hi)

/-- An actual omission theorem. A set of at most omega-two coded ambient
relations satisfying the incompatibility test misses one binary triangle. -/
theorem omit_pattern (g : Guesses V D) (u : V.AtMost U V.omegaTwo)
    (n : ∀ H, V.mem H U → Horn V H)
    (big : ¬ V.AtMost (V.power V.omegaOne) V.omegaTwo) :
    ∃ F, ∀ H, V.mem H U → ∀ A, ¬ Pattern V H F A := by
  by_contra no
  obtain ⟨J,j⟩ := tags g
  obtain ⟨X,x⟩ := V.cartesian D V.omegaTwo
  obtain ⟨Y,y⟩ := V.cartesian U X
  obtain ⟨R,r⟩ := V.defineRel (V.power V.omegaOne) Y _ (recordsDP V D J)
  apply big
  apply IU16410.ZFCModel.trans _ (product_low y (inf_two V) u
    (product_low x (inf_two V) g.size (V.refl_bound _)))
  apply disjoint_codes r
  · intro S _
    obtain ⟨F,f⟩ := colors g j S
    obtain ⟨H,h,A,p⟩ : ∃ H, V.mem H U ∧ ∃ A, Pattern V H F A := by
      by_contra bad
      exact no ⟨F,fun z hz w e => bad ⟨z,hz,w,e⟩⟩
    obtain ⟨L,l,a⟩ := reflect_ladder g p.1 H
    have d := ev_mem p.1 (ev_mem j.1 l)
    refine ⟨_,pair_of y h (pair_of x l d),?_⟩
    simp only [Record,π₀_pair,π₁_pair,arg,res]
    exact ⟨F,A,f,p,rfl,a⟩
  intro S T b s t w v q
  have h : Horn V (π₀ V b) ∧ V.mem (arg V b) D := by
    obtain ⟨H,k,hH,hk,rfl⟩ := (y _).mp w
    obtain ⟨L,d,hL,_,rfl⟩ := (x _).mp hk
    simp only [π₀_pair,arg,π₁_pair]
    exact ⟨n _ hH,hL⟩
  have a := record_subset g j h.1 h.2 ((V.laws.power_spec _ _).mp s) v q
  have c := record_subset g j h.1 h.2 ((V.laws.power_spec _ _).mp t) q v
  exact V.laws.ext _ _ fun i => ⟨a i,c i⟩

theorem interval_bound (g : Guesses V D) (u : ScaleAt V T)
    (n : ∀ H, V.mem H U → Horn V H)
    (r : ∀ F, ∃ H, V.mem H U ∧ ∃ A, Pattern V H F A) : V.AtMost T U := by
  have l : ¬ V.AtMost U V.omegaTwo := by
    intro a
    obtain ⟨F,h⟩ := omit_pattern g a n (fun z =>
      smaller u.1.1 u.1.2.1 (IU16410.ZFCModel.trans (sym_bound u.2.2.2.1) z))
    obtain ⟨H,t,A,p⟩ := r F
    exact h _ t A p
  obtain ⟨_,j,_,k⟩ := critical_size u.1 l
  exact IU16410.ZFCModel.trans k (sub_bound j)

end Interval
end IU1636.Relative
