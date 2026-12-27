import IU13BLTraceEval

/-! Surjectivity for the actual filter of relabelled conditions in the
same extension. Injectivity is used to recover the very condition
which made a translated edge active. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
open IU13B1.SmallNames Emb.Eval
variable {M : ZFCModel.{0}} {Q : IU11121.Forcing.Order M.toSets}
  (L : Presentation Q) {Z : Set M.obj} (z : Generic Q Z)
  {f b F : M.obj} {T : (extension L z).obj}

theorem Relabel.active (m : M.Map f L.carrier b) (inj : M.InjOn f L.carrier)
    (tf : LabelFilter L z f T) (tr : Relabel.Trace M L.carrier f F) :
    Relabel.MatchesChildren (extension L z) (filterObj L z) T (check L z F) := by
  let i := base L z
  intro x y h
  obtain ⟨a,u,k,rfl,rfl⟩ := Emb.Eval.old_edge (T := F) i h
  constructor
  · rintro c ⟨p,ph,t⟩
    obtain ⟨d,r,k',rfl,rfl⟩ := Emb.Eval.old_edge (T := a) i t
    obtain ⟨q,hq,e⟩ := (filter_mem L z (i.j r)).mp ph
    obtain rfl := i.inj q r e
    obtain ⟨v,s,dv,qs,uv⟩ := (tr a u k).1 d q ((L.valid _).mpr (z.valid _ hq)) k'
    exact ⟨_,(i.graph _ _ _).mpr dv,_,(tf _).mpr ⟨q,hq,congrArg i.j (map_at m qs)⟩,
      (i.graph _ _ _).mpr uv⟩
  · rintro v ⟨s,sh,t⟩
    obtain ⟨d,r,k',rfl,rfl⟩ := Emb.Eval.old_edge (T := u) i t
    obtain ⟨c,p,hp,cp,pr,cd⟩ := (tr a u k).2 d r k'
    obtain ⟨q,hq,e⟩ := (tf _).mp sh
    have eq := i.inj (M.app f q) r e
    obtain rfl := inj q p ((L.valid _).mpr (z.valid _ hq)) hp (eq.trans (map_at m pr).symm)
    exact ⟨_,(i.graph _ _ _).mpr cd,_,(filter_mem L z _).mpr ⟨q,hq,rfl⟩,
      (i.graph _ _ _).mpr cp⟩

theorem label_surjective (m : M.Map f L.carrier b) (inj : M.InjOn f L.carrier)
    (tf : LabelFilter L z f T) (Y : (extension L z).obj) :
    ∃ u, Value (extension L z) T (check L z u) Y := by
  obtain ⟨a,v⟩ := generated L z Y
  obtain ⟨F,tr,u,t⟩ := Relabel.total m a
  obtain ⟨D,d,ma⟩ := IU16410.CohenRealization.ground_transitive_cover
    (extension L z) (check L z a)
  exact ⟨u,(Relabel.active L z m inj tf tr).value
    (((base L z).graph _ _ _).mpr t) ((val_iff d ma).mp v)⟩

end IU13B1.Large.Lift
