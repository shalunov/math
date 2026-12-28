import IU13BPreparePreserve

namespace IU13B1.Prepare
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU11121.Forcing IU11121.Extension
open IU13B.ModelBT.Line.Lz IU13B1.Large
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {D X T C R S Q U Y H V F B I W K Z i j n f d p q x y a b : M.obj}
set_option maxHeartbeats 1300000

theorem lower (M : ZFCModel.{0}) : M.AtMost M.omegaOne (M.power M.omega) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,_,h,l⟩ := below_cardinal M.laws.omegaOne_spec.1 bad
  have z : M.mem M.empty (M.power M.omega) :=
    (M.laws.power_spec _ _).mpr fun _ u => (M.laws.empty_spec _ u).elim
  obtain ⟨f,m,o⟩ := onto_of_small (ZFCModel.trans l (below_one h)) ⟨_,z⟩
  obtain ⟨X,x⟩ := M.cut M.omega (M.env f)
    (fun s => ∃ y, M.atPair (s 1) (s 0) y ∧ ¬M.mem (s 0) y) (by int16410)
  change ∀ i, M.mem i X ↔ M.mem i M.omega ∧ ∃ y, M.atPair f i y ∧ ¬M.mem i y at x
  obtain ⟨i,hi,t⟩ := o X ((M.laws.power_spec _ _).mpr fun _ v => ((x _).mp v).1)
  have n : ¬M.mem i X := by
    intro v
    obtain ⟨_,y,u,p⟩ := (x i).mp v
    exact p ((t.symm.trans (map_at m u)) ▸ v)
  exact n ((x i).mpr ⟨hi,_,(m.2 _ hi).2,by rwa [t]⟩)

variable (A : Presentation (order M I)) {W₀ : Set M.obj} (h : Generic (order M I) W₀)

include A h in
theorem appears (pr : M.Product M.omegaOne (M.power M.omega) I)
    (hx : M.mem x (M.power M.omega)) :
    ∃ i, M.mem i M.omegaOne ∧ ∃ p ∈ W₀, M.atPair p i x := by
  obtain ⟨D,d⟩ := M.cut A.carrier (push M.omegaOne (M.env x))
    (fun s => ∃ i, M.mem i (s 1) ∧ M.atPair (s 0) i (s 2)) (by int16410)
  change ∀ p, M.mem p D ↔ M.mem p A.carrier ∧ ∃ i, M.mem i M.omegaOne ∧ M.atPair p i x at d
  obtain ⟨p,v,t⟩ := h.meets (d := D) (by
    intro p hp
    obtain ⟨q,s,u,z⟩ := add_value pr hp hx
    exact ⟨q,(d _).mpr ⟨(A.valid _).mpr s,z⟩,s,hp,u⟩)
  obtain ⟨_,i,hi,u⟩ := (d _).mp t
  exact ⟨i,hi,p,v,u⟩

theorem upper (pr : M.Product M.omegaOne (M.power M.omega) I) :
    (extension A h).AtMost (check A h (M.power M.omega)) (check A h M.omegaOne) := by
  let E := extension A h
  let e := SmallNames.base A h
  obtain ⟨R,r⟩ := E.relate (e.j (M.power M.omega)) (e.j M.omegaOne) (E.env (filterObj A h))
    (fun s => ∃ p, E.mem p (s 2) ∧ E.atPair p (s 1) (s 0)) (by int16410)
  change E.Rel (e.j (M.power M.omega)) (e.j M.omegaOne) R (fun x i =>
    ∃ p, E.mem p (filterObj A h) ∧ E.atPair p i x) at r
  apply disjoint_codes r
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := (e.members _ _).mp hx
    obtain ⟨i,hi,p,hp,v⟩ := appears A h pr hu
    exact ⟨_,(e.mem _ _).mpr hi,e.j p,(in_filter A h p).mpr hp,(e.graph _ _ _).mpr v⟩
  rintro x y i hx hy hi ⟨p,hp,v⟩ ⟨q,hq,w⟩
  obtain ⟨u,_,rfl⟩ := (e.members _ _).mp hx
  obtain ⟨v',_,rfl⟩ := (e.members _ _).mp hy
  obtain ⟨j,_,rfl⟩ := (e.members _ _).mp hi
  obtain ⟨p',s,rfl⟩ := (filter_mem A h _).mp hp
  obtain ⟨q',t,rfl⟩ := (filter_mem A h _).mp hq
  obtain ⟨a,ha,l,k⟩ := h.directed _ s _ t
  have b : Cond M M.omega I a := h.valid a ha
  apply congrArg e.j
  exact b.2.2 j u v' (l.2.2 _ ((e.graph p' j u).mp v)) (k.2.2 _ ((e.graph q' j v').mp w))

theorem collapse_ch (pr : M.Product M.omegaOne (M.power M.omega) I) :
    (extension A h).Equinum ((extension A h).power (extension A h).omega) (extension A h).omegaOne := by
  have u := upper A h pr
  rw [same_reals A h (collapse_closed A),first_preserved A h (collapse_closed A)] at u
  exact ZFCModel.antisymm u (lower _)

theorem prepared (s : IU16410.Consistent Premise) :
    ∃ N : ZFCModel.{0}, Countable N.obj ∧ Premise N ∧ N.Equinum (N.power N.omega) N.omegaOne := by
  obtain ⟨V,δ,k,_,b,_,_,lift⟩ := Ground.small_ground s
  obtain ⟨I,t⟩ := V.cartesian V.omegaOne (V.power V.omega)
  obtain ⟨A⟩ := present V I
  have sm : Large.Small V δ A.carrier := b.1.collapse t (fun p hp =>
    (V.laws.power_spec _ _).mpr (show Cond V V.omega I p from (A.valid _).mp hp).1)
  obtain ⟨G,g,_,c,w,l,m⟩ := lift _ A sm V.empty (empty_condition V I)
  exact ⟨_,c,⟨_,_,w,l,m⟩,collapse_ch A g t⟩

end IU13B1.Prepare
