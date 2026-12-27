import IU11122SignedBoundedLusin

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}

/-- Enumerate precisely the interval tags contained in u, padding
the rejected rows by the actual empty tag. -/
theorem open_realization (rc : Rays V S c) (book : OpenBook V S c J H)
    (sub : V.sub u S) (op : OpenOnLine V S u) :
    ∃ p f, OpenRecipeRun V S c J H p f u := by
  obtain ⟨Q,sq⟩ := signed_pool V
  obtain ⟨e,me,onto⟩ := open_catalog_enumeration sq book.1
  obtain ⟨r,rel⟩ := V.relate V.omega J (push e (push H (push u (V.env (openPad V)))))
    (fun z => ∃ i a, V.atPair (z 2) (z 0) i ∧ V.atPair (z 3) i a ∧
      ((V.sub a (z 4) ∧ z 1 = i) ∨ (¬ V.sub a (z 4) ∧ z 1 = z 5))) (by int16410)
  change V.Rel V.omega J r (fun n j => ∃ i a, V.atPair e n i ∧ V.atPair H i a ∧
    ((V.sub a u ∧ j = i) ∨ (¬ V.sub a u ∧ j = openPad V))) at rel
  obtain ⟨p,mp,sel⟩ := select rel (by
    intro n mn
    have row := me.2 _ mn
    have ha := (book.2.1.2 _ row.1).2
    by_cases h : V.sub (V.app H (V.app e n)) u
    · exact ⟨_,row.1,_,_,row.2,ha,.inl ⟨h,rfl⟩⟩
    exact ⟨_,pad_mem book.1,_,_,row.2,ha,.inr ⟨h,rfl⟩⟩)
  have choice (n) (mn : V.mem n V.omega) :
      (V.sub (V.app H (V.app e n)) u ∧ V.app p n = V.app e n) ∨
      (¬ V.sub (V.app H (V.app e n)) u ∧ V.app p n = openPad V) := by
    obtain ⟨i,a,ni,ia,h⟩ := sel _ mn
    rw [map_at me ni,map_at book.2.1 ia]
    exact h
  obtain ⟨f,v,run⟩ := interpret_open_recipe rc book mp
  have same : v = u := by
    apply V.laws.ext
    intro z
    rw [run.union]
    constructor
    · rintro ⟨n,mn,m⟩
      rw [run.events.2.2 _ mn] at m
      rcases choice _ mn with ⟨su,eq⟩|⟨_,eq⟩
      · rw [eq] at m
        exact su _ m
      rw [eq,decode_pad_iff.mp (book.2.2 _ (pad_mem book.1))] at m
      exact (V.laws.empty_spec _ m).elim
    intro mz
    obtain ⟨l,r,lt,hit,all⟩ := op _ (sub _ mz) mz
    obtain ⟨n,mn,eq⟩ := onto _ (pair_mem_open book.1 lt)
    have rd := decode_pair_iff.mp (book.2.2 _ (pair_mem_open book.1 lt))
    have incl : V.sub (V.app H (V.app e n)) u := by
      rw [eq]
      intro y my
      exact all _ ((rd _).mp my).1 ((rd _).mp my).2
    have tag := ((choice _ mn).resolve_right (fun h => h.1 incl)).2
    exact ⟨n,mn,by rw [run.events.2.2 _ mn,tag,eq]; exact (rd _).mpr ⟨sub _ mz,hit⟩⟩
  subst v
  exact ⟨p,f,run⟩

/-- Every prefix uses the charge of the union of the first n events,
so repeated codes and padding do not add a spurious extra charge. -/
theorem union_ceiling_iff (pr : Probability V.toSets S c η)
    (mf : V.Map f V.omega c) (un : UnionSeq V.toSets f u)
    (pref : Prefixes V c f g) :
    Small V η u n ↔ ∀ i, V.mem i V.omega → Small V η (V.app g i) n := by
  unfold Small
  rw [pr.2.2.2.2.2.2 _ _ pref.1 pref.increasing (pref.union mf un)]
  exact ⟨fun no i hi m => no ⟨i,hi,m⟩,fun sm ⟨i,hi,m⟩ => sm _ hi m⟩

end
end IU11122
