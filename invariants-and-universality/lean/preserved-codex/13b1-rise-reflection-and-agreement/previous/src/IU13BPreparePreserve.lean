import IU13BPrepareDecisions

namespace IU13B1.Prepare
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU11121.Forcing IU11121.Extension
open IU13B.ModelBT.Line.Lz IU13B1.Large
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A D X T C R S Q U Y H V F B I W K Z i j n f d p q x y a b : M.obj}
set_option maxHeartbeats 1300000

theorem characteristic (M : ZFCModel.{0}) (Y : M.obj) :
    ∃ f, M.Map f M.omega M.omega ∧ ∀ i, M.mem i M.omega → (M.mem i Y ↔ M.app f i = M.empty) := by
  obtain ⟨R,r⟩ := M.relate M.omega M.omega (push Y (M.env M.empty))
    (fun s => M.mem (s 0) (s 2) ↔ s 1 = s 3) (by int16410)
  apply select r
  intro i hi
  have z := M.laws.infinity.1.1
  by_cases m : M.mem i Y
  · exact ⟨_,z,iff_of_true m rfl⟩
  exact ⟨_,M.laws.infinity.1.2 _ z,iff_of_false m (M.succ_ne _)⟩

theorem old_real (closed : ClosedOrder L) (Y : (extension L g).obj)
    (s : (extension L g).sub Y (extension L g).omega) :
    ∃ X, M.sub X M.omega ∧ check L g X = Y := by
  let E := extension L g
  let e := SmallNames.base L g
  obtain ⟨F,m,t⟩ := characteristic E Y
  have nat : e.j M.omega = E.omega := e.natural
  obtain ⟨f,w,c⟩ := no_sequences L g closed M.omega F
    (show E.Map F E.omega (e.j M.omega) from by rw [nat]; exact m)
  obtain ⟨X,h⟩ := M.cut M.omega (push f (M.env M.empty))
    (fun z => M.atPair (z 1) (z 0) (z 2)) (by int16410)
  change ∀ i, M.mem i X ↔ M.mem i M.omega ∧ M.atPair f i M.empty at h
  have sub : M.sub X M.omega := fun _ a => ((h _).mp a).1
  refine ⟨X,sub,E.laws.ext _ _ ?_⟩
  intro x
  change E.mem x (e.j X) ↔ E.mem x Y
  by_cases hx : E.mem x (e.j M.omega)
  · obtain ⟨i,hi,rfl⟩ := (e.members _ _).mp hx
    have o : E.mem (e.j i) E.omega := nat ▸ (e.mem _ _).mpr hi
    have v : E.app F (e.j i) = e.j (M.app f i) := c i hi
    rw [e.mem,h,and_iff_right hi,t _ o,v,←e.zero]
    exact ⟨fun p => congrArg _ (map_at w p),fun p => (e.inj _ _ p) ▸ (w.2 _ hi).2⟩
  exact iff_of_false (fun a => hx (sub_image e sub _ a))
    (fun a => hx (nat.symm ▸ s _ a))

theorem same_reals (closed : ClosedOrder L) :
    check L g (M.power M.omega) = (extension L g).power (extension L g).omega := by
  let E := extension L g
  let e := SmallNames.base L g
  apply E.laws.ext
  intro x
  change E.mem x (e.j (M.power M.omega)) ↔ E.mem x (E.power E.omega)
  rw [e.members,E.laws.power_spec]
  constructor
  · rintro ⟨y,h,rfl⟩
    rw [←e.natural]
    exact sub_image e ((M.laws.power_spec _ _).mp h)
  intro s
  obtain ⟨y,p,a⟩ := old_real L g closed _ s
  exact ⟨y,(M.laws.power_spec _ _).mpr p,a⟩

theorem no_enumeration (closed : ClosedOrder L) :
    ¬(extension L g).AtMost (check L g M.omegaOne) (extension L g).omega := by
  let E := extension L g
  let e := SmallNames.base L g
  intro l
  obtain ⟨F,h,o⟩ := onto_of_small l ⟨_,(e.mem _ _).mpr M.laws.omegaOne_spec.2.1⟩
  obtain ⟨f,m,t⟩ := no_sequences L g closed _ F h
  apply M.regular_one.2.2 M.omega M.laws.omegaOne_spec.2.1
  refine ⟨f,m,fun x hx => ?_⟩
  obtain ⟨y,hy,q⟩ := o _ ((e.mem _ _).mpr hx)
  have r : E.mem y (e.j M.omega) := by rw [e.natural]; exact hy
  obtain ⟨i,hi,rfl⟩ := (e.members _ _).mp r
  exact ⟨i,hi,.inl (e.inj _ _ (q.symm.trans (t _ hi)))⟩

theorem first_preserved (closed : ClosedOrder L) :
    check L g M.omegaOne = (extension L g).omegaOne := by
  let E := extension L g
  let e := SmallNames.base L g
  have a := ord_image e M.laws.omegaOne_spec.1.1
  have b := E.laws.omegaOne_spec
  have l := (ord_compare a b.1.1).resolve_right (fun h => no_enumeration L g closed (below_one h))
  have r : E.sub (e.j M.omegaOne) E.omegaOne := by
    apply (ord_compare b.1.1 a).resolve_right
    intro t
    obtain ⟨i,hi,v⟩ := (e.members _ _).mp t
    have s := Names.checked_size e (below_one hi)
    rw [v,e.natural] at s
    exact smaller b.1 b.2.1 s
  exact E.laws.ext _ _ fun x => ⟨r x,l x⟩

end IU13B1.Prepare
