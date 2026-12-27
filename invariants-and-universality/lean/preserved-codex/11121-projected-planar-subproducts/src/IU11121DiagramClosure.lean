import IU11121Diagram
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

theorem countable_one (V : ZFCModel.{0}) (x : V.obj) : V.AtMost (V.singleton x) V.omega := by
  obtain ⟨n,hn,eq⟩ := fin_single V x
  exact ZFCModel.trans (small_of_equinum eq) (sub_bound (V.omega_ord.1 _ hn))

theorem enlarge (hs : V.sub s L) (sm : V.AtMost s V.omega) (ha : V.mem a L) :
    ∃ t, V.sub t L ∧ V.AtMost t V.omega ∧ V.sub s t ∧ V.mem a t := by
  obtain ⟨t,tl,tm,st,at'⟩ := Extension.double_bound (V := V) ⟨V.omega_card,.inl rfl⟩ hs
    (fun z h => ((Forcing.singleton_iff V.laws _ _).mp h).symm ▸ ha) sm (countable_one V a)
  exact ⟨t,tl,tm,st,at' _ ((Forcing.singleton_iff V.laws _ _).mpr rfl)⟩

def DiagramSet (V : ZFCModel.{0}) (i p Q L b : V.obj) :=
  ∀ a, V.mem a b ↔ V.sub a p ∧ ∃ s, Recorded V i p Q L V.omega s a

theorem diagrams (V : ZFCModel.{0}) (i p Q L : V.obj) : ∃ b, DiagramSet V i p Q L b := by
  obtain ⟨b,h⟩ := V.cut (V.power p) (push i (push p (push Q (push L (V.env V.omega)))))
    (fun z => ∃ s, Recorded V (z 1) (z 2) (z 3) (z 4) (z 5) s (z 0))
    (by exact D.some (dRecorded V 2 3 4 5 6 0 1))
  exact ⟨b,fun a => (h a).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)⟩

def Pool (V : ZFCModel.{0}) (p L : V.obj) :=
  UnionOf V.toSets (V.power p) (V.power (V.power p)) L

theorem Pool.event (pool : Pool V p L) (sub : V.sub a p) : V.mem a L :=
  (pool _).mpr (.inl ((V.laws.power_spec _ _).mpr sub))

theorem DiagramSet.start (db : DiagramSet V i p Q L b) (pool : Pool V p L) (sub : V.sub a p)
    (basic : ∀ s x y v, V.mem a s → Sound V i p Q s x y v → (V.mem a v ↔ V.atPair a x y)) :
    V.mem a b := by
  have m := (Forcing.singleton_iff V.laws a a).mpr rfl
  refine (db a).mpr ⟨sub,V.singleton a,fun t h => ?_,countable_one V _,m,
    fun x y v _ _ h => basic _ x y v m h⟩
  rw [(Forcing.singleton_iff V.laws _ _).mp h]
  exact pool.event sub

theorem DiagramSet.diff (db : DiagramSet V i p Q L b) (pool : Pool V p L)
    (ha : V.mem a b) (hd : V.mem d b) (df : Diff V.toSets a d e) : V.mem e b := by
  obtain ⟨ap,s,sl,sm,sa,da⟩ := (db _).mp ha
  obtain ⟨_,u,ul,um,ud,dd⟩ := (db _).mp hd
  have ep : V.sub e p := fun t ht => ap _ ((df t).mp ht).1
  obtain ⟨w,wl,wm,sw,uw⟩ := Extension.double_bound (V := V) ⟨V.omega_card,.inl rfl⟩ sl ul sm um
  obtain ⟨r,rl,rm,wr,er⟩ := enlarge wl wm (pool.event ep)
  refine (db e).mpr ⟨ep,r,rl,rm,er,?_⟩
  intro x y v hx hy hv
  have sd : V.sub s r := fun _ h => wr _ (sw _ h)
  have ud' : V.sub u r := fun _ h => wr _ (uw _ h)
  exact (hv.2.2.2.1 a d e (sd _ sa) (ud' _ ud) er df).trans
    ((and_congr (da _ _ _ hx hy (hv.shrink sd)) (not_congr (dd _ _ _ hx hy (hv.shrink ud')))).trans
      (df _).symm)

end
end IU11121.Spectra
