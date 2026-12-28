import NativeFaceCover1634

/-! Each fixed face has internally countably many assigned inputs. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
open IU1634.Syntax.LMSW
noncomputable section
namespace Face
variable {V : ZFCModel.{0}} {K k m F H A B T U x y z w a b c d : V.obj}


theorem combine {P Q : V.obj → Prop} (p : Narrow V V.omega P) (q : Narrow V V.omega Q) :
    Narrow V V.omega (fun x => P x ∨ Q x) := by
  obtain ⟨S,s,u⟩ := p
  obtain ⟨T,t,v⟩ := q
  exact ⟨join V S T,join_bound ⟨V.omega_card,.inl rfl⟩ s t,fun _ h =>
    (join_iff _ _ _ _).mpr (h.imp (u _) (v _))⟩

theorem pull_rank (f : Ranks V k K F) (u : V.mem a K) {P : V.obj → Prop}
    (p : Narrow V V.omega P) :
    Narrow V V.omega (fun x => Within V a x ∧ P (rankAt V F a x)) := by
  obtain ⟨S,b,d⟩ := p
  obtain ⟨T,t⟩ := V.defineSet (V.succ a) (fun x => V.mem (rankAt V F a x) S)
    (DP.mem ((DF.const _ _).ev (DF.input _)) (DF.const _ S))
  refine ⟨T,IU16410.ZFCModel.trans ?_ b,fun _ h => (t _).mpr ⟨h.1,d _ h.2⟩⟩
  obtain ⟨g,m,w⟩ := V.func T S (rankAt V F a) ((DF.const _ _).ev (DF.input _))
    (fun _ h => ((t _).mp h).2)
  refine ⟨_,m,?_⟩
  intro i j hi hj e
  apply (f _ u).2 _ _ ((t _).mp hi).1 ((t _).mp hj).1
  rw [←w _ hi,←w _ hj,ev_map m hi,ev_map m hj,e]

theorem short_width (h : Ranks V V.omegaOne V.omegaTwo H) (u : V.mem b V.omegaTwo)
    (c : V.obj) : Narrow V V.omega (Short V H b c) := by
  by_cases p : Within V b c
  · have l : Narrow V V.omega (Within V (rankAt V H b c)) :=
      ⟨_,within_bound ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec (h.mem u p),fun _ t => t⟩
    obtain ⟨S,q,z⟩ := pull_rank h u l
    exact ⟨S,q,fun _ t => z _ t.2⟩
  · exact ⟨V.omega,V.refl_bound _,fun _ t => (p t.1).elim⟩

theorem anchor_width (f : Ranks V V.omegaTwo K F) (h : Ranks V V.omegaOne V.omegaTwo H)
    (u : V.mem a K) (b c : V.obj) : Narrow V V.omega (Anchor V F H a b c) := by
  by_cases p : Within V a b ∧ Within V a c
  · have l := combine (short_width h (f.mem u p.1) (rankAt V F a c))
      (short_width h (f.mem u p.2) (rankAt V F a b))
    obtain ⟨S,q,z⟩ := pull_rank f u l
    exact ⟨S,q,fun _ t => z _ t.2.2⟩
  · exact ⟨V.omega,V.refl_bound _,fun _ t => (p ⟨t.1,t.2.1⟩).elim⟩

theorem seat_width (f : Ranks V V.omegaTwo K F) (h : Ranks V V.omegaOne V.omegaTwo H)
    (u : V.mem a K) (v : V.mem b K) (w : V.mem c K) :
    Narrow V V.omega (Seat V F H a b c) :=
  combine (anchor_width f h u b c) (combine (anchor_width f h v a c) (anchor_width f h w a b))

end Face
end
end IU1634.Native
